"""2-SAT sprint solver: unit propagation + iterative Tarjan SCC.

Reads a batch of 2-SAT instances (first line T, then per instance `N M`
followed by M clauses `a b`) from /input/<id>.in (or stdin when run
locally) and writes one SAT/UNSAT line per instance to /output/<id>.out
(or stdout).

Literal encoding: variable i (1-based) is literal 2*(i-1) when positive
and 2*(i-1)+1 when negative; a literal's complement is its code ^ 1.
Clause (a|b) is the two implications ~a -> b and ~b -> a.

Pipeline per instance:
- Build the implication graph once. When there are more clauses than
  variables, literal codes come from a precomputed table indexed by the
  raw literal (one O(n) build, then a lookup per literal instead of a
  branch plus arithmetic); otherwise codes are computed inline, which
  is cheaper when clauses are few.
- If the instance has any unit clause, run unit propagation first:
  a forced-true literal forces every literal reachable from it, and a
  contradiction found here decides the instance without any SCC work.
  Propagation is complete in the usual sense: forcing literal l true
  also forces the complement of every predecessor of ~l, because the
  contrapositive edge is in the graph as a forward edge out of ~l.
- Whatever propagation leaves unassigned cannot reach an assigned
  literal and back: an edge out of an assigned-true literal would have
  forced its target, and an edge into an assigned-false literal would
  have forced its source (through the contrapositive). So the remaining
  literals form a closed subgraph and Tarjan runs on that alone.
- Iterative Tarjan with an explicit iterator stack (chains 2000 deep
  would blow Python's recursion limit); as soon as a finished component
  holds both x and ~x the instance is UNSAT and the solver stops.
- The outer loop only starts from literals that occur in some clause:
  an isolated literal is a singleton component that can never
  contradict its own complement.

Parsing is one bulk read().split() + map(int, ...) in C.
"""

import os
import sys


def solve_one(n, m, nums, p):
    """Decide one instance. nums holds all ints; clauses start at p.

    Returns (satisfiable, new_p).
    """
    nn = n << 1
    adj = [[] for _ in range(nn)]
    used = bytearray(nn)
    starts = []
    units = []
    if m > n:
        # Code table: raw literal a (in -n..n) -> literal code.
        # index by a + n; slot n holds the unused code for 0.
        table = [0] * (nn + 1)
        for v in range(1, n + 1):
            table[n + v] = (v - 1) << 1
            table[n - v] = ((v - 1) << 1) | 1
        for _ in range(m):
            a = nums[p]
            b = nums[p + 1]
            p += 2
            if b == -a:
                continue  # tautology: always true, no edges
            la = table[a + n]
            lb = table[b + n]
            if la == lb:
                units.append(la)
                continue
            na = la ^ 1
            nb = lb ^ 1
            adj[na].append(lb)
            adj[nb].append(la)
            if not used[na]:
                used[na] = 1
                starts.append(na)
            if not used[nb]:
                used[nb] = 1
                starts.append(nb)
    else:
        for _ in range(m):
            a = nums[p]
            b = nums[p + 1]
            p += 2
            if b == -a:
                continue
            if a > 0:
                la = (a - 1) << 1
            else:
                la = ((-a - 1) << 1) | 1
            if b > 0:
                lb = (b - 1) << 1
            else:
                lb = ((-b - 1) << 1) | 1
            if la == lb:
                units.append(la)
                continue
            na = la ^ 1
            nb = lb ^ 1
            adj[na].append(lb)
            adj[nb].append(la)
            if not used[na]:
                used[na] = 1
                starts.append(na)
            if not used[nb]:
                used[nb] = 1
                starts.append(nb)

    # Unit propagation, only when the instance has a unit clause.
    # value[l]: 0 unassigned, 1 true, 2 false (per literal).
    value = bytearray(nn)
    if units:
        stack = []
        for u in units:
            if value[u] == 2:
                return False, p
            if not value[u]:
                value[u] = 1
                value[u ^ 1] = 2
                stack.append(u)
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if value[w] == 2:
                    return False, p
                if not value[w]:
                    value[w] = 1
                    value[w ^ 1] = 2
                    stack.append(w)
        if all(value):
            return True, p

    # Iterative Tarjan SCC over the unassigned literals; stop early on
    # a contradictory component.
    index = [-1] * nn
    low = [0] * nn
    onstack = bytearray(nn)
    comp = [-1] * nn
    path = []
    nxt_index = 0
    comp_id = 0

    for s in starts:
        if index[s] >= 0 or value[s]:
            continue
        index[s] = nxt_index
        low[s] = nxt_index
        nxt_index += 1
        path.append(s)
        onstack[s] = 1
        stack = [(s, iter(adj[s]))]
        while stack:
            v, it = stack[-1]
            descended = False
            for w in it:
                if value[w]:
                    continue  # assigned by propagation: not residual
                iw = index[w]
                if iw < 0:
                    index[w] = nxt_index
                    low[w] = nxt_index
                    nxt_index += 1
                    path.append(w)
                    onstack[w] = 1
                    stack.append((w, iter(adj[w])))
                    descended = True
                    break
                elif onstack[w] and iw < low[v]:
                    low[v] = iw
            if not descended:
                stack.pop()
                if stack:
                    pv = stack[-1][0]
                    lv = low[v]
                    if lv < low[pv]:
                        low[pv] = lv
                if low[v] == index[v]:
                    # v is the root of a finished component: pop it.
                    while True:
                        w = path.pop()
                        onstack[w] = 0
                        if comp[w ^ 1] == comp_id:
                            return False, p
                        comp[w] = comp_id
                        if w == v:
                            break
                    comp_id += 1
    return True, p


def main():
    # The real grader mounts the case at /input/<id>.in and takes
    # /output/<id>.out; the kit's process driver stands in for those
    # mounts with MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR.
    input_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    output_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    in_path = None
    out_path = None
    if os.path.isdir(input_dir):
        names = sorted(n for n in os.listdir(input_dir) if n.endswith(".in"))
        if names:
            name = names[0]
            in_path = os.path.join(input_dir, name)
            if os.path.isdir(output_dir):
                base = name[:-3] if name.endswith(".in") else name
                out_path = os.path.join(output_dir, base + ".out")
    if in_path is not None:
        with open(in_path, "rb") as f:
            data = f.read()
    else:
        data = sys.stdin.buffer.read()

    nums = list(map(int, data.split()))
    if not nums:
        return
    t = nums[0]
    p = 1
    out = []
    for _ in range(t):
        n = nums[p]
        m = nums[p + 1]
        p += 2
        sat, p = solve_one(n, m, nums, p)
        out.append("SAT" if sat else "UNSAT")

    text = "\n".join(out) + "\n"
    if out_path is not None:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
