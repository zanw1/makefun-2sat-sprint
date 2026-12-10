"""2-SAT sprint solver: iterative Tarjan SCC over the implication graph.

Reads a batch of 2-SAT instances (first line T, then per instance `N M`
followed by M clauses `a b`) from /input/<id>.in (or stdin when run
locally) and writes one SAT/UNSAT line per instance to /output/<id>.out
(or stdout).

Speed notes (all standard practice, implemented from scratch here):
- one bulk parse: read().split() + map(int, ...) in C.
- literal v (1-based) is node 2*(v-1); its negation is node^1, so the
  contrapositive edge is never built by hand: clause (a|b) adds
  (not a -> b) and (not b -> a).
- tautologies (a|-a) add no edges and are skipped while building.
- iterative Tarjan with an explicit work stack: chains 2000 deep would
  blow Python's default recursion limit, so no recursion anywhere.
- only SAT/UNSAT is needed, so as soon as a finished component holds
  both x and ~x the instance is UNSAT and the solver stops early.
- adjacency as list-of-lists; the DFS outer loop skips visited nodes.
"""

import os
import sys


def solve_one(n, m, nums, p):
    """Decide one instance. nums holds all ints; clauses start at p.

    Returns (satisfiable, new_p).
    """
    nn = n << 1
    adj = [[] for _ in range(nn)]
    seen = bytearray(nn)
    used = []
    # Build the implication graph: clause (a|b) -> edges ~a->b, ~b->a.
    for _ in range(m):
        a = nums[p]
        b = nums[p + 1]
        p += 2
        if b == -a:
            continue  # tautology: always true, no edges
        if a > 0:
            la = (a - 1) << 1
        else:
            la = ((-a - 1) << 1) | 1
        if b > 0:
            lb = (b - 1) << 1
        else:
            lb = ((-b - 1) << 1) | 1
        na = la ^ 1
        nb = lb ^ 1
        adj[na].append(lb)
        adj[nb].append(la)
        if not seen[na]:
            seen[na] = 1
            used.append(na)
        if not seen[nb]:
            seen[nb] = 1
            used.append(nb)

    # Iterative Tarjan SCC (iterator-stack frames: an iterator resumes
    # where it stopped, so no per-edge index bookkeeping); stop early on
    # a contradictory component.
    index = [-1] * nn
    low = [0] * nn
    onstack = bytearray(nn)
    comp = [-1] * nn
    path = []          # nodes on the current DFS path (the Tarjan stack)
    nxt_index = 0
    comp_id = 0

    for s in used:
        if index[s] >= 0:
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
