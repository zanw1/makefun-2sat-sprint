import os
import gc

gc.disable()


class Node(list):
    __slots__ = ("neg", "val", "num")

    def __init__(self, num):
        self.num = num
        self.val = 0


POS = [Node(i) for i in range(2001)]
NEG = [Node(-i) for i in range(2001)]
for _a, _b in zip(POS, NEG):
    _a.neg = _b
    _b.neg = _a
TOK = dict(zip(map(b"%d".__mod__, range(-2000, 2001)), NEG[:0:-1] + POS))
STAMP = 1


class _Fallback(Exception):
    pass


def tarjan(n, units):
    # Rare budget-overflow path: rebuild int adjacency from the node graph.
    adj = [[] for _ in range(4001)]
    for v in range(1, n + 1):
        adj[v] = [w.num for w in POS[v]]
        adj[-v] = [w.num for w in NEG[v]]
    value = bytearray((n << 1) + 1)
    stack = []
    for u in units:
        u = u.num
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
    index = [0] * ((n << 1) + 1)
    low = [0] * ((n << 1) + 1)
    onstack = bytearray((n << 1) + 1)
    comp = [-1] * ((n << 1) + 1)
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


def solve_one(n, m, units):
    global STAMP
    stamp = STAMP
    STAMP += 2
    neg_stamp = -stamp
    trail = []
    budget = 10 * m + 8192
    work = 0
    for u in units:
        if u.val == neg_stamp:
            return False
        if u.val != stamp:
            u.val = stamp
            u.neg.val = neg_stamp
            trail.append(u)
    i = 0
    while i < len(trail):
        v = trail[i]
        i += 1
        work += len(v)
        for w in v:
            wv = w.val
            if wv == neg_stamp:
                return False
            if wv != stamp:
                w.val = stamp
                w.neg.val = neg_stamp
                trail.append(w)
    if work > budget:
        raise _Fallback
    if n <= 700 and n <= m and m * 2 <= n * 3:
        order = sorted(POS[1:n + 1], key=lambda x: len(x) + len(x.neg), reverse=True)
    else:
        order = POS[1:n + 1]
    dpos = []
    dfirst = []
    dmark = []
    dstage = []
    pos = 0
    while True:
        while pos < n:
            v = order[pos]
            if v.val == stamp or v.val == neg_stamp or not v or not v.neg:
                pos += 1
                continue
            break
        if pos >= n:
            return True
        v = order[pos]
        first = v if len(v) <= len(v.neg) else v.neg
        dpos.append(pos)
        dfirst.append(first)
        dmark.append(len(trail))
        dstage.append(0)
        lit = first
        while True:
            mark = len(trail)
            ok = True
            if lit.val == neg_stamp:
                ok = False
            elif lit.val != stamp:
                lit.val = stamp
                lit.neg.val = neg_stamp
                trail.append(lit)
                i = mark
                while i < len(trail) and ok:
                    vv = trail[i]
                    i += 1
                    work += len(vv)
                    for w in vv:
                        wv = w.val
                        if wv == neg_stamp:
                            ok = False
                            break
                        if wv != stamp:
                            w.val = stamp
                            w.neg.val = neg_stamp
                            trail.append(w)
            if ok:
                if work > budget:
                    raise _Fallback
                pos = dpos[-1] + 1
                break
            while True:
                if not dpos:
                    return False
                mk = dmark[-1]
                while len(trail) > mk:
                    x = trail.pop()
                    x.val = 0
                    x.neg.val = 0
                if dstage[-1] == 0:
                    dstage[-1] = 1
                    lit = dfirst[-1].neg
                    break
                dpos.pop()
                dfirst.pop()
                dmark.pop()
                dstage.pop()
            if work > budget:
                raise _Fallback


def main():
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
        chunk = os.read(fd, 4096)
        if not chunk:
            break
        chunks.append(chunk)
    raw = b"".join(chunks).split()
    toks = list(map(TOK.get, raw))
    out = []
    prev_n = 0
    p = 1
    for _ in range(toks[0].num):
        n = toks[p].num
        mx = toks[p + 1]
        m = mx.num if mx is not None else int(raw[p + 1])
        if prev_n:
            list(map(list.clear, POS[:prev_n + 1]))
            list(map(list.clear, NEG[:prev_n + 1]))
        prev_n = n
        off = p + 2
        end = off + 2 * m
        seg = toks[off:end]
        it = iter(seg)
        units = []
        for a, b in zip(it, it):
            a.neg.append(b)
            b.neg.append(a)
            if a is b:
                units.append(a)
        try:
            out.append("SAT" if solve_one(n, m, units) else "UNSAT")
        except _Fallback:
            out.append("SAT" if tarjan(n, units) else "UNSAT")
        p = end
    text = ("\n".join(out) + "\n").encode()
    if out_path is not None:
        fd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
        os.write(fd, text)
    else:
        os.write(1, text)
    os._exit(0)


if __name__ == "__main__":
    main()
