import os
import gc

gc.disable()


class Node(list):
    __slots__ = ("neg", "val", "id")

    def __init__(self, _=0):
        self.val = 0


POS = list(map(Node, range(2001)))
NEG = list(map(Node, range(2001)))
POS[0].neg = NEG[0]
NEG[0].neg = POS[0]
POS[0].id = 0
NEG[0].id = 0
NODE_BY_E = [None] * 65536
for _v in range(1, 2001):
    _a = POS[_v]
    _b = NEG[_v]
    _a.neg = _b
    _b.neg = _a
    _a.id = _v
    _b.id = -_v
    _x = _v + 16256 if _v & 128 else _v
    _e = 0x8080 | (_x & 127) | ((_x >> 8) << 8)
    NODE_BY_E[_e] = _a
    NODE_BY_E[_e + 4096] = _b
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
        j = i + 12288
        if j < size:
            j = data.rfind(b"\n", i, j) + 1
        else:
            j = size
        parts.append(swar_chunk(data[i:j]))
        i = j
    return memoryview(b"".join(parts)).cast("H")


def tarjan(n):
    index = [0] * 4001
    low = [0] * 4001
    comp = [-1] * 4001
    onstack = bytearray(4001)
    path = []
    nxt = 1
    comp_id = 0
    for pool, sgn in ((POS, 1), (NEG, -1)):
        for vi in range(1, n + 1):
            s = pool[vi]
            sid = sgn * vi
            if index[sid] or not s:
                continue
            index[sid] = low[sid] = nxt
            nxt += 1
            path.append(s)
            onstack[sid] = 1
            stack = [(s, iter(s))]
            while stack:
                v, it = stack[-1]
                vid = v.id
                descended = False
                for w in it:
                    wid = w.id
                    iw = index[wid]
                    if not iw:
                        index[wid] = low[wid] = nxt
                        nxt += 1
                        path.append(w)
                        onstack[wid] = 1
                        stack.append((w, iter(w)))
                        descended = True
                        break
                    elif onstack[wid] and iw < low[vid]:
                        low[vid] = iw
                if not descended:
                    stack.pop()
                    if stack:
                        pid = stack[-1][0].id
                        if low[vid] < low[pid]:
                            low[pid] = low[vid]
                    if low[vid] == index[vid]:
                        while True:
                            w = path.pop()
                            wid = w.id
                            onstack[wid] = 0
                            if comp[-wid] == comp_id:
                                return False
                            comp[wid] = comp_id
                            if w is v:
                                break
                        comp_id += 1
    return True


def solve_one(n, m, units):
    global STAMP
    stamp = STAMP
    STAMP += 2
    neg_stamp = -stamp
    trail = []
    tapp = trail.append
    budget = 40 * m + 8192
    work = 0
    for u in units:
        if u.val == neg_stamp:
            return False
        if u.val != stamp:
            u.val = stamp
            u.neg.val = neg_stamp
            tapp(u)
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
            tapp(w)
    if work > budget:
        raise _Fallback
    dpos = []
    dfirst = []
    dmark = []
    dstage = []
    pos = 1
    while True:
        if len(trail) == n:
            return True
        while pos <= n:
            v = POS[pos]
            if v.val == stamp or v.val == neg_stamp or not v or not v.neg:
                pos += 1
                continue
            break
        if pos > n:
            return True
        v = POS[pos]
        dpos.append(pos)
        dfirst.append(v)
        dmark.append(len(trail))
        dstage.append(0)
        lit = v
        while True:
            mark = len(trail)
            ok = True
            if lit.val == neg_stamp:
                ok = False
            elif lit.val != stamp:
                lit.val = stamp
                lit.neg.val = neg_stamp
                tapp(lit)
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
                        tapp(w)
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
            any(map(list.clear, POS[1:prev_n + 1]))
            any(map(list.clear, NEG[1:prev_n + 1]))
        prev_n = n
        off = p + 2
        end = off + 2 * m
        seg = toks[off:end]
        units = []
        ua = units.append
        for ea, eb in zip(seg[::2], seg[1::2]):
            a = nb[ea]
            b = nb[eb]
            a.neg.append(b)
            b.neg.append(a)
            if a is b:
                ua(a)
        try:
            out.append("SAT" if solve_one(n, m, units) else "UNSAT")
        except _Fallback:
            out.append("SAT" if tarjan(n) else "UNSAT")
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
