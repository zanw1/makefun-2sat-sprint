import os
import gc

gc.disable()


class Node(list):
    __slots__ = ("neg", "val")

    def __init__(self, _=0):
        self.val = 0


POS = list(map(Node, range(2001)))
NEG = list(map(Node, range(2001)))
for _a, _b in zip(POS, NEG):
    _a.neg = _b
    _b.neg = _a
NODE_BY_E = [None] * 65536
for _v in range(1, 2001):
    _x = _v + 16256 if _v & 128 else _v
    _e = (128 | (_x & 255)) | ((128 | (_x >> 8)) << 8)
    NODE_BY_E[_e] = POS[_v]
    NODE_BY_E[_e + 4096] = NEG[_v]
TR = bytes.maketrans(b"0123456789- \n",
                     bytes([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 64, 128, 128]))
ONES_CACHE = {}
STAMP = 1


class _Fallback(Exception):
    pass


def swar_chunk(data):
    td = data.translate(TR)
    size = len(td)
    dig = int.from_bytes(td, "little")
    ones = ONES_CACHE.get(size)
    if ones is None:
        ones = int.from_bytes(b"\x01" * size, "little")
        ONES_CACHE[size] = ones
    sep = (dig >> 7) & ones
    sign = (dig >> 6) & ones
    isdig = ones ^ sep ^ sign
    cond0 = isdig & (sep >> 8)
    cond1 = isdig & (cond0 >> 8)
    val = ((dig & (cond0 * 255)) << 8) + (dig & (cond1 * 255)) * 655360
    cond2 = isdig & (cond1 >> 8)
    if cond2:
        val += (dig & (cond2 * 255)) * 1677721600
        cond3 = isdig & (cond2 >> 8)
        if cond3:
            val += (dig & (cond3 * 255)) * 4294967296000
            cond4 = isdig & (cond3 >> 8)
            if cond4:
                val += ((dig & (cond4 * 255)) << 40) * 10000
    carry = isdig * 255 + (sign << 8)
    val += (carry & sep) << 12
    val += (val & (sep << 7)) * 127
    enc = val | sep * 32896
    return enc.to_bytes(size + 1, "little").translate(None, b"\x00")


def header_val(e):
    high = (e >> 8) & 127
    if high >= 63:
        return (e & 127) | ((high - 64) << 8) | 128
    return (e & 127) | (high << 8)


def parse(data):
    if data[-1:] != b"\n":
        data += b"\n"
    parts = []
    i = 0
    size = len(data)
    while i < size:
        j = i + 8192
        if j < size:
            j = data.rfind(b"\n", i, j) + 1
        else:
            j = size
        parts.append(swar_chunk(data[i:j]))
        i = j
    return memoryview(b"".join(parts)).cast("H")


def tarjan(n, seg):
    adj = [[] for _ in range(4001)]
    units = []
    it = iter(seg)
    for ea, eb in zip(it, it):
        va = header_val(ea)
        vb = header_val(eb)
        a = va - 4096 if va > 4096 else va
        b = vb - 4096 if vb > 4096 else vb
        if va > 4096:
            a = -a
        if vb > 4096:
            b = -b
        adj[-a].append(b)
        adj[-b].append(a)
        if ea == eb:
            units.append(a)
    value = bytearray((n << 1) + 1)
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
            if wv == stamp:
                continue
            if wv == neg_stamp:
                return False
            w.val = stamp
            w.neg.val = neg_stamp
            trail.append(w)
    if work > budget:
        raise _Fallback
    if n <= 700 and n <= m and m * 2 <= n * 3:
        order = sorted(POS[1:n + 1], key=lambda x: len(x) + len(x.neg),
                       reverse=True)
        pos = 0
        bound = n
    else:
        order = POS
        pos = 1
        bound = n + 1
    dpos = []
    dfirst = []
    dmark = []
    dstage = []
    while True:
        if len(trail) == n:
            return True
        while pos < bound:
            v = order[pos]
            if v.val == stamp or v.val == neg_stamp or not v or not v.neg:
                pos += 1
                continue
            break
        if pos >= bound:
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
                        if wv == stamp:
                            continue
                        if wv == neg_stamp:
                            ok = False
                            break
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
        chunk = os.read(fd, 1048576)
        if not chunk:
            break
        chunks.append(chunk)
    toks = parse(chunks[0] if len(chunks) == 1 else b"".join(chunks))
    out = []
    prev_n = 0
    p = 1
    total = header_val(toks[0])
    nb = NODE_BY_E
    for _ in range(total):
        n = header_val(toks[p])
        m = header_val(toks[p + 1])
        if prev_n:
            list(map(list.clear, POS[1:prev_n + 1]))
            list(map(list.clear, NEG[1:prev_n + 1]))
        prev_n = n
        off = p + 2
        end = off + 2 * m
        seg = toks[off:end]
        it = iter(seg)
        units = []
        for ea, eb in zip(it, it):
            a = nb[ea]
            b = nb[eb]
            a.neg.append(b)
            b.neg.append(a)
            if ea == eb:
                units.append(a)
        try:
            out.append("SAT" if solve_one(n, m, units) else "UNSAT")
        except _Fallback:
            out.append("SAT" if tarjan(n, seg) else "UNSAT")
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
