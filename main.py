import os
import sys
import _json
import gc

gc.disable()
_TRANS = bytes.maketrans(b" \n\t\r", b",,,,")


class _Ctx:
    object_hook = None
    object_pairs_hook = None
    parse_int = int
    parse_float = float
    parse_constant = None
    strict = True


_SCAN = _json.make_scanner(_Ctx())
_ADJ = [[] for _ in range(4001)]


class _Fallback(Exception):
    pass


def tarjan(n, adj, units):
    nn = (n << 1) + 1
    value = bytearray(nn)
    if units:
        stack = []
        for u in units:
            if value[u] == 2:
                return False
            if not value[u]:
                value[u] = 1
                value[-u] = 2
                stack.append(u)
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if value[w] == 2:
                    return False
                if not value[w]:
                    value[w] = 1
                    value[-w] = 2
                    stack.append(w)
    index = [0] * nn
    low = [0] * nn
    onstack = bytearray(nn)
    comp = [-1] * nn
    path = []
    nxt = 1
    comp_id = 0
    for s in range(-n, n + 1):
        if s == 0 or index[s] or value[s] or not adj[s]:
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
                        if comp[-w] == comp_id:
                            return False
                        comp[w] = comp_id
                        if w == v:
                            break
                    comp_id += 1
    return True


def solve_one(n, m, nums, off, adj):
    units = []
    uapp = units.append
    for a, b in zip(nums[off:off + 2 * m:2], nums[off + 1:off + 2 * m:2]):
        adj[-a].append(b)
        adj[-b].append(a)
        if a == b:
            uapp(a)

    value = bytearray((n << 1) + 1)
    trail = []
    stack = []
    budget = 10 * m + 8192
    work = 0

    def prop(lit):
        nonlocal work
        stack.clear()
        stack.append(lit)
        val = value
        adjl = adj
        tapp = trail.append
        spop = stack.pop
        sext = stack.extend
        while stack:
            v = spop()
            vv = val[v]
            if vv == 2:
                return False
            if vv:
                continue
            val[v] = 1
            val[-v] = 2
            tapp(v)
            nbrs = adjl[v]
            work += len(nbrs)
            sext(nbrs)
        return True

    def undo(mark):
        val = value
        while len(trail) > mark:
            v = trail.pop()
            val[v] = 0
            val[-v] = 0

    try:
        if units:
            stack.clear()
            stack.extend(units)
            val = value
            tapp = trail.append
            spop = stack.pop
            sext = stack.extend
            while stack:
                v = spop()
                vv = val[v]
                if vv == 2:
                    return False
                if vv:
                    continue
                val[v] = 1
                val[-v] = 2
                tapp(v)
                nbrs = adj[v]
                work += len(nbrs)
                sext(nbrs)
        if work > budget:
            raise _Fallback
        if n <= 700 and n <= m and m * 2 <= n * 3:
            degs = [0] * (n + 1)
            for v in range(1, n + 1):
                degs[v] = len(adj[v]) + len(adj[-v])
            order = sorted(range(1, n + 1), key=degs.__getitem__, reverse=True)
        else:
            order = range(1, n + 1)
        dpos = []
        dfirst = []
        dmark = []
        dstage = []
        pos = 0
        while True:
            len_la = len_lb = 0
            while pos < n:
                v = order[pos]
                if value[v]:
                    pos += 1
                    continue
                la = adj[v]
                lb = adj[-v]
                len_la = len(la)
                len_lb = len(lb)
                if not len_la or not len_lb:
                    pos += 1
                    continue
                break
            if pos >= n:
                return True
            v = order[pos]
            first = v if len_la <= len_lb else -v
            dpos.append(pos)
            dfirst.append(first)
            dmark.append(len(trail))
            dstage.append(0)
            if prop(first):
                if work > budget:
                    raise _Fallback
                pos += 1
                continue
            while True:
                if not dpos:
                    return False
                undo(dmark[-1])
                if dstage[-1] == 0:
                    dstage[-1] = 1
                    if prop(-dfirst[-1]):
                        pos = dpos[-1] + 1
                        break
                    if work > budget:
                        raise _Fallback
                    continue
                dpos.pop()
                dfirst.pop()
                dmark.pop()
                dstage.pop()
    except _Fallback:
        return tarjan(n, adj, units)


def main():
    sys.setrecursionlimit(10000)
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    try:
        names = [x for x in os.listdir(in_dir) if x.endswith(".in")]
    except OSError:
        names = []
    in_path = None
    out_path = None
    if names:
        name = sorted(names)[0]
        in_path = os.path.join(in_dir, name)
        if os.path.isdir(out_dir):
            out_path = os.path.join(out_dir, name[:-3] + ".out")
    fd = os.open(in_path, os.O_RDONLY) if in_path is not None else 0
    chunks = []
    while True:
        chunk = os.read(fd, 65536)
        if not chunk:
            break
        chunks.append(chunk)
    data = b"".join(chunks)
    nums = _SCAN("[" + data.translate(_TRANS).strip(b",").decode("latin1") + "]", 0)[0]
    adj = _ADJ
    p = 1
    out = []
    prev_n = 0
    for _ in range(nums[0]):
        n = nums[p]
        m = nums[p + 1]
        if prev_n:
            list(map(list.clear, adj[:prev_n + 1]))
            list(map(list.clear, adj[4001 - prev_n:]))
        prev_n = n
        out.append("SAT" if solve_one(n, m, nums, p + 2, adj) else "UNSAT")
        p += 2 + 2 * m
    text = ("\n".join(out) + "\n").encode()
    if out_path is not None:
        fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
        os.write(fd, text)
    else:
        os.write(1, text)
    os._exit(0)


if __name__ == "__main__":
    main()
