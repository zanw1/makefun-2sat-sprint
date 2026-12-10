"""2-SAT sprint v5 (research variant): morphology hybrid, encoding split.

- n <= 700 (many-small / random-threshold / unit / dense-mix batches):
  bounded DPLL propagation over signed literals (literal = raw input
  int, complement = -x, arrays indexed x+n). Signed build needs no code
  table and appends already-parsed ints (~25% faster build, measured).
  Decisions in descending total-degree order (C map(len)/map(add) +
  C sort), majority polarity first (occurrences of l = out-degree of
  ~l, so majority literal = smaller own out-degree). Backtrack restores
  a bytearray snapshot (C memcpy). Work/decision budget overflow falls
  back to rebuilding in code encoding + Tarjan (rare, bounded).
- n > 700 (chains / large / sparse-large): compact codes
  (complement = code ^ 1, direct indexing; measured faster for Tarjan),
  unit propagation if units exist, iterative Tarjan, early exit.
  Sparse-large tracks start nodes; dense scans all 2n skipping empties.
- Parse: bytes.translate + stdlib _json C scanner (import ~free,
  unlike import json), split()+map(int) fallback if _json missing.
- Clauses paired by zip(it, it) over a C-sliced segment. Unit (a|a)
  records a unit + single edge ~a->a; tautology (a|-a) adds self-loops,
  harmless. os.write + os._exit(0) skips shutdown GC.
"""

import os
import sys
from operator import add

_TRANS = bytes.maketrans(b" \n\t\r", b",,,,")
_TABLE = [0] * 4001
_TABLE[1:2001] = range(0, 4000, 2)    # table[v] = 2*(v-1)
_TABLE[2001:] = range(3999, 0, -2)    # table[-v] = 2*(v-1)+1 (wraps)


class _Fallback(Exception):
    pass


def parse(data):
    try:
        import _json

        class Ctx:
            object_hook = None
            object_pairs_hook = None
            parse_int = int
            parse_float = float
            parse_constant = None
            strict = True

        scan = _json.make_scanner(Ctx())
        return scan("[" + data.translate(_TRANS).strip(b",").decode() + "]", 0)[0]
    except Exception:
        pass
    return list(map(int, data.split()))


def build_signed(n, seg):
    adj = [[] for _ in range((n << 1) + 1)]
    units = []
    it = iter(seg)
    for a, b in zip(it, it):
        if a == b:
            units.append(a)
            adj[n - a].append(a)
            continue
        adj[n - a].append(b)
        adj[n - b].append(a)
    return adj, units


def solve_dpll(n, m, adj, units):
    value = bytearray((n << 1) + 1)
    budget = 10 * m + 8192
    work = [0]

    def propagate(lit):
        stack = [lit]
        while stack:
            v = stack.pop()
            vv = value[v + n]
            if vv == 2:
                return False
            if vv:
                continue
            value[v + n] = 1
            value[n - v] = 2
            nbrs = adj[v + n]
            work[0] += len(nbrs)
            if work[0] > budget:
                raise _Fallback
            for w in nbrs:
                vw = value[w + n]
                if vw == 2:
                    return False
                if not vw:
                    stack.append(w)
        return True

    for u in units:
        if not propagate(u):
            return False
    # adj[:n] = negative literals -n..-1; reversed aligns with v=1..n.
    degs = list(map(add, map(len, adj[n + 1:]), map(len, reversed(adj[:n]))))
    order = [v for _, v in sorted(zip(degs, range(1, n + 1)), reverse=True)]
    decisions = [0]

    def search(pos):
        while pos < n and value[order[pos] + n]:
            pos += 1
        if pos >= n:
            return True
        decisions[0] += 1
        if decisions[0] > 512:
            raise _Fallback
        v = order[pos]
        first = v if len(adj[n + v]) <= len(adj[n - v]) else -v
        snap = value[:]
        if propagate(first) and search(pos + 1):
            return True
        value[:] = snap
        if propagate(-first) and search(pos + 1):
            return True
        value[:] = snap
        return False

    return search(0)


def build_code(n, seg, track_starts):
    nn = n << 1
    adj = [[] for _ in range(nn)]
    units = []
    table = _TABLE
    it = iter(seg)
    if track_starts:
        used = bytearray(nn)
        starts = []
        for a, b in zip(it, it):
            la = table[a]
            lb = table[b]
            if la == lb:
                units.append(la)
                adj[la ^ 1].append(la)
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
        return adj, units, starts
    for a, b in zip(it, it):
        la = table[a]
        lb = table[b]
        if la == lb:
            units.append(la)
            adj[la ^ 1].append(la)
            continue
        adj[la ^ 1].append(lb)
        adj[lb ^ 1].append(la)
    return adj, units, None


def solve_tarjan_code(n, adj, units, starts):
    nn = n << 1
    value = bytearray(nn)
    if units:
        stack = []
        for u in units:
            if value[u] == 2:
                return False
            if not value[u]:
                value[u] = 1
                value[u ^ 1] = 2
                stack.append(u)
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if value[w] == 2:
                    return False
                if not value[w]:
                    value[w] = 1
                    value[w ^ 1] = 2
                    stack.append(w)
        if all(value):
            return True
    index = [-1] * nn
    low = [0] * nn
    onstack = bytearray(nn)
    comp = [-1] * nn
    path = []
    nxt = 0
    comp_id = 0
    for s in starts if starts is not None else range(nn):
        if index[s] >= 0 or value[s] or not adj[s]:
            continue
        index[s] = nxt
        low[s] = nxt
        nxt += 1
        path.append(s)
        onstack[s] = 1
        stack = [(s, iter(adj[s]))]
        while stack:
            v, it = stack[-1]
            descended = False
            for w in it:
                if value[w]:
                    continue
                iw = index[w]
                if iw < 0:
                    index[w] = nxt
                    low[w] = nxt
                    nxt += 1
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
                    if low[v] < low[pv]:
                        low[pv] = low[v]
                if low[v] == index[v]:
                    while True:
                        w = path.pop()
                        onstack[w] = 0
                        if comp[w ^ 1] == comp_id:
                            return False
                        comp[w] = comp_id
                        if w == v:
                            break
                    comp_id += 1
    return True


def solve_one(n, m, seg):
    if n <= 700:
        adj, units = build_signed(n, seg)
        try:
            return solve_dpll(n, m, adj, units)
        except _Fallback:
            adj, units, starts = build_code(n, seg, False)
            return solve_tarjan_code(n, adj, units, starts)
    adj, units, starts = build_code(n, seg, m * 2 < (n << 1))
    return solve_tarjan_code(n, adj, units, starts)


def main():
    sys.setrecursionlimit(10000)
    in_path = None
    out_path = None
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    try:
        names = [x for x in os.listdir(in_dir) if x.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = sorted(names)[0]
        in_path = os.path.join(in_dir, name)
        if os.path.isdir(out_dir):
            out_path = os.path.join(out_dir, name[:-3] + ".out")
    fd = os.open(in_path, os.O_RDONLY) if in_path is not None else 0
    chunks = []
    while True:
        chunk = os.read(fd, 1 << 22)
        if not chunk:
            break
        chunks.append(chunk)
        if len(chunk) < (1 << 22):
            break
    data = b"".join(chunks)
    if not data.strip():
        os._exit(0)
    nums = parse(data)
    p = 1
    out = []
    for _ in range(nums[0]):
        n = nums[p]
        m = nums[p + 1]
        seg = nums[p + 2:p + 2 + 2 * m]
        p += 2 + 2 * m
        out.append("SAT" if solve_one(n, m, seg) else "UNSAT")
    text = ("\n".join(out) + "\n").encode()
    if out_path is not None:
        fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
        os.write(fd, text)
    else:
        os.write(1, text)
    os._exit(0)


if __name__ == "__main__":
    main()
