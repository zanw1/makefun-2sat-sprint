import os
import gc

gc.disable()


class Node(list):
    __slots__ = ("neg", "val", "id")


POS = [Node(())]
NEG = [Node(())]
POS[0].neg = NEG[0]
NEG[0].neg = POS[0]
POS[0].val = NEG[0].val = 0
NB = [None] * 65536
ONES = int.from_bytes(b"\x01" * 24576, "little")
MASK15 = ONES * 15
CLEAR = {}
STAMP = 0
TARJAN = """
import sys
sys.setrecursionlimit(10000)
def tarjan(n):
    for v in range(1, n + 1):
        POS[v].id = v
        NEG[v].id = -v
    index = [0] * 4001
    low = [0] * 4001
    comp = [-1] * 4001
    onstack = bytearray(4001)
    path = []
    state = [1, 0, False]
    def dfs(v):
        vid = v.id
        index[vid] = low[vid] = state[0]
        state[0] += 1
        path.append(v)
        onstack[vid] = 1
        for w in v.neg:
            wid = w.id
            iw = index[wid]
            if not iw:
                dfs(w)
                if low[wid] < low[vid]:
                    low[vid] = low[wid]
            elif onstack[wid] and iw < low[vid]:
                low[vid] = iw
        if low[vid] == index[vid]:
            cid = state[1]
            while True:
                w = path.pop()
                wid = w.id
                onstack[wid] = 0
                if comp[-wid] == cid:
                    state[2] = True
                comp[wid] = cid
                if w is v:
                    break
            state[1] = cid + 1
    for pool, sgn in ((POS, 1), (NEG, -1)):
        for vi in range(1, n + 1):
            s = pool[vi]
            if not index[sgn * vi] and s.neg:
                dfs(s)
                if state[2]:
                    return False
    return True
"""


def hd(code):
    f = code - 32832
    tth = f // 25600
    r = f - tth * 25600
    th = r // 2560
    lower = r - th * 2560
    u = lower // 257
    rem = lower - u * 257
    h = rem // 17
    return u + 10 * (rem - h * 17) + 100 * h + 1000 * th + 10000 * tth


def parse(data):
    if data[-1:] != b"\n":
        data += b"\n"
    parts = []
    i = 0
    size = len(data)
    carry = b""
    while i < size:
        take = 24576 - len(carry)
        chunk = carry + data[i:i + take] if carry else data[i:i + take]
        i += take
        s = len(chunk)
        if i < size:
            k = chunk.rfind(b" ")
            k2 = chunk.rfind(b"\n")
            if k2 > k:
                k = k2
            carry = chunk[k + 1:]
            ones = ONES
            mask15 = MASK15
        else:
            ones = int.from_bytes(b"\x01" * s, "little")
            mask15 = ones * 15
        x = int.from_bytes(chunk, "little")
        isdig = (x >> 4) & ones
        sign = (x >> 3) & (x >> 2) & ones
        sep = ones ^ isdig ^ sign
        dig = x & mask15
        c0 = isdig & (sep >> 8)
        c1 = isdig & (c0 >> 8)
        val = (dig & ((c0 | c1) * 255)) * 65792
        c2 = isdig & (c1 >> 8)
        if c2:
            val += (dig & (c2 * 255)) * 285212672
            c3 = isdig & (c2 >> 8)
            if c3:
                val += (dig & (c3 * 255)) * 10995116277760
                c4 = isdig & (c3 >> 8)
                if c4:
                    val += (dig & (c4 * 255)) * 28147497671065600
        val &= sep * 65535
        val += ((isdig * 255 + (sign << 8)) & sep) << 13
        val += sep * 32832
        parts.append(val.to_bytes(s + 1, "little").translate(None, b"\x00"))
    return memoryview(b"".join(parts)).cast("H")


def solve(n, m, units):
    global STAMP
    STAMP += 2
    stamp = STAMP
    neg_stamp = -stamp
    trail = []
    tapp = trail.append
    budget = 40 * m + 8192
    work = 0
    for u in units:
        if u.val is neg_stamp:
            return False
        if u.val is not stamp:
            u.val = stamp
            u.neg.val = neg_stamp
            tapp(u)
    for v in trail:
        for w in v.neg:
            wv = w.val
            if wv is stamp:
                continue
            if wv is neg_stamp:
                return False
            w.val = stamp
            w.neg.val = neg_stamp
            tapp(w)
    stack = []
    sapp = stack.append
    pos = 1
    pool = POS
    while True:
        if len(trail) == n:
            return True
        while pos <= n:
            v = pool[pos]
            vv = v.val
            if vv is stamp or vv is neg_stamp or not v or not v.neg:
                pos += 1
                continue
            break
        if pos > n:
            return True
        sapp((pos << 32) | (len(trail) << 1))
        lit = pool[pos]
        while True:
            mark = len(trail)
            ok = True
            if lit.val is neg_stamp:
                ok = False
            elif lit.val is not stamp:
                lit.val = stamp
                lit.neg.val = neg_stamp
                tapp(lit)
                i = mark
                try:
                    while ok:
                        vv = trail[i]
                        i += 1
                        adj = vv.neg
                        work += len(adj)
                        for w in adj:
                            wv = w.val
                            if wv is stamp:
                                continue
                            if wv is neg_stamp:
                                ok = False
                                break
                            w.val = stamp
                            w.neg.val = neg_stamp
                            tapp(w)
                except IndexError:
                    pass
            if ok:
                if work > budget:
                    raise OverflowError
                pos = (stack[-1] >> 32) + 1
                break
            while True:
                if not stack:
                    return False
                code = stack[-1]
                mk = (code >> 1) & 0x7FFFFFFF
                for x in trail[mk:]:
                    x.val = 0
                    x.neg.val = 0
                del trail[mk:]
                if not code & 1:
                    stack[-1] = code | 1
                    lit = pool[code >> 32].neg
                    break
                stack.pop()
            if work > budget:
                raise OverflowError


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
        name = min(names)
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
    total = hd(toks[0])
    nb = NB
    for _ in range(total):
        n = hd(toks[p])
        m = hd(toks[p + 1])
        if n >= len(POS):
            pa = POS.append
            na = NEG.append
            for v in range(len(POS), n + 1):
                a = Node(())
                b = Node(())
                pa(a)
                na(b)
                a.neg = b
                b.neg = a
                a.val = 0
                b.val = 0
                q, u = divmod(v, 10)
                q, t = divmod(q, 10)
                code = 257 * u + t + 17 * (q % 10) + 2560 * (q // 10) + 32832
                nb[code] = a
                nb[code + 8192] = b
        if prev_n:
            lst = CLEAR.get(prev_n)
            if lst is None:
                lst = POS[1:prev_n + 1] + NEG[1:prev_n + 1]
                CLEAR[prev_n] = lst
            any(map(list.clear, lst))
        prev_n = n
        seg = toks[p + 2:p + 2 + 2 * m]
        units = []
        ua = units.append
        for ea, eb in zip(seg[::2], seg[1::2]):
            a = nb[ea]
            b = nb[eb]
            a.append(b)
            b.append(a)
            if a is b:
                ua(a)
        try:
            out.append("SAT" if solve(n, m, units) else "UNSAT")
        except OverflowError:
            if "tarjan" not in globals():
                exec(TARJAN, globals())
            out.append("SAT" if tarjan(n) else "UNSAT")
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
