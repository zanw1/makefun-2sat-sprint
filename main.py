"""2-SAT sprint v6: morphology-adaptive bounded propagation.

Recipe (measured on p1/p2 + synthetic hidden shapes, py3.13):
- Signed build everywhere except sparse-large: literal = raw input int,
  complement = -x, adjacency indexed x+n, so building appends already
  parsed ints with no code-table lookup. Propagation pushes the whole
  neighbour list with extend() and checks values at pop time.
- Bounded DPLL: unit propagation, then decisions with majority polarity
  first (occurrences of l = out-degree of ~l, so the majority literal
  is the one with smaller own out-degree), bytearray snapshot backtrack
  (C memcpy). Decision order is descending total degree only in the
  random-threshold band (n <= 700 and n <= m <= 1.5n), where it avoids
  budget blowups; index order elsewhere, where the degree sort costs
  more than it saves (planted / chain / dense shapes).
- n > 700 with m >= n (chains, large instances): bounded DPLL in index
  order beats Tarjan by a wide margin on chains.
- n > 700 with m < n (sparse / mid batches): DPLL hits its decision
  budget there and signed Tarjan is slow, so use compact codes
  (complement = code ^ 1, direct indexing) with unit propagation,
  start-node tracking when very sparse, and iterative Tarjan.
- DPLL work/decision budget overflow falls back to signed Tarjan
  reusing the same adjacency (no rebuild), unit propagation first.
- Parse: bytes.translate + stdlib _json C scanner (cheap to import,
  unlike import json), split()+map(int) fallback if _json is missing.
- I/O: MAKEFUN_INPUT_DIR/MAKEFUN_OUTPUT_DIR (first *.in -> *.out) when
  present, else stdin -> stdout. os.write + os._exit(0) skips shutdown.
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
        return scan("[" + data.translate(_TRANS).strip(b",").decode("latin1") + "]", 0)[0]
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


def solve_dpll(n, m, adj, units, deg_order):
    value = bytearray((n << 1) + 1)
    budget = 10 * m + 8192
    work = 0
    decisions = 0

    def propagate(lit, value=value, adj=adj, n=n):
        nonlocal work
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
            work += len(nbrs)
            if work > budget:
                raise _Fallback
            stack.extend(nbrs)
        return True

    for u in units:
        if not propagate(u):
            return False
    if deg_order:
        # adj[:n] holds literals -n..-1; reversed aligns with v = 1..n.
        degs = [0] + list(map(add, map(len, adj[n + 1:]), map(len, reversed(adj[:n]))))
        order = sorted(range(1, n + 1), key=degs.__getitem__, reverse=True)
    else:
        order = range(1, n + 1)

    def search(pos, value=value, adj=adj, n=n, order=order):
        nonlocal decisions
        while pos < n and value[order[pos] + n]:
            pos += 1
        if pos >= n:
            return True
        decisions += 1
        if decisions > 512:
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


def tarjan_signed(n, adj, units):
    nn = (n << 1) + 1
    value = bytearray(nn)
    if units:
        stack = []
        for u in units:
            if value[u + n] == 2:
                return False
            if not value[u + n]:
                value[u + n] = 1
                value[n - u] = 2
                stack.append(u)
        while stack:
            v = stack.pop()
            for w in adj[v + n]:
                if value[w + n] == 2:
                    return False
                if not value[w + n]:
                    value[w + n] = 1
                    value[n - w] = 2
                    stack.append(w)
    index = [0] * nn
    low = [0] * nn
    onstack = bytearray(nn)
    comp = [-1] * nn
    path = []
    nxt = 1
    comp_id = 0
    for s in range(-n, n + 1):
        if s == 0 or index[s + n] or value[s + n] or not adj[s + n]:
            continue
        index[s + n] = low[s + n] = nxt
        nxt += 1
        path.append(s)
        onstack[s + n] = 1
        stack = [(s, iter(adj[s + n]))]
        while stack:
            v, it = stack[-1]
            descended = False
            for w in it:
                if value[w + n]:
                    continue
                iw = index[w + n]
                if not iw:
                    index[w + n] = low[w + n] = nxt
                    nxt += 1
                    path.append(w)
                    onstack[w + n] = 1
                    stack.append((w, iter(adj[w + n])))
                    descended = True
                    break
                elif onstack[w + n] and iw < low[v + n]:
                    low[v + n] = iw
            if not descended:
                stack.pop()
                if stack:
                    pv = stack[-1][0]
                    if low[v + n] < low[pv + n]:
                        low[pv + n] = low[v + n]
                if low[v + n] == index[v + n]:
                    while True:
                        w = path.pop()
                        onstack[w + n] = 0
                        if comp[n - w] == comp_id:
                            return False
                        comp[w + n] = comp_id
                        if w == v:
                            break
                    comp_id += 1
    return True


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


def tarjan_code(n, adj, units, starts):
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
    index = [0] * nn
    low = [0] * nn
    onstack = bytearray(nn)
    comp = [-1] * nn
    path = []
    nxt = 1
    comp_id = 0
    for s in starts if starts is not None else range(nn):
        if index[s] or value[s] or not adj[s]:
            continue
        index[s] = low[s] = nxt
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
                if not iw:
                    index[w] = low[w] = nxt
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
    if n > 700 and m < n:
        adj, units, starts = build_code(n, seg, m * 2 < (n << 1))
        return tarjan_code(n, adj, units, starts)
    adj, units = build_signed(n, seg)
    deg_order = n <= 700 and n <= m and m * 2 <= n * 3
    try:
        return solve_dpll(n, m, adj, units, deg_order)
    except _Fallback:
        return tarjan_signed(n, adj, units)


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
