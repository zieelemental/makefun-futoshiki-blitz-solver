import os
import sys

# Futoshiki solver: bitmask domains, queue-driven propagation
# (singleton elimination in rows/columns, inequality bounds carried
# through empty cells, hidden singles), MRV branching.

_cache = {}


def tables(n):
    t = _cache.get(n)
    if t is None:
        full = (1 << n) - 1
        peers = []
        for r in range(n):
            for c in range(n):
                p = [r * n + cc for cc in range(n) if cc != c]
                p += [rr * n + c for rr in range(n) if rr != r]
                peers.append(tuple(p))
        units = []
        for r in range(n):
            units.append(tuple(range(r * n, r * n + n)))
        for c in range(n):
            units.append(tuple(rr * n + c for rr in range(n)))
        above = [0] * (n + 1)   # bits for values > v
        below = [0] * (n + 1)   # bits for values < v
        for v in range(1, n + 1):
            above[v] = full & ~((1 << v) - 1)
            below[v] = (1 << (v - 1)) - 1
        cell_units = [(r, n + c) for r in range(n) for c in range(n)]
        t = (full, peers, units, above, below, cell_units)
        _cache[n] = t
    return t


def solve(n, grid, ineq):
    full, peers, units, above, below, cell_units = tables(n)
    m = n * n
    dom0 = [full] * m
    greater = [[] for _ in range(m)]  # greater[i]: cells that must exceed i
    lesser = [[] for _ in range(m)]   # lesser[i]: cells that must be below i
    deg = [0] * m
    init = []
    seen_init = bytearray(m)
    for i, v in enumerate(grid):
        if v:
            dom0[i] = 1 << (v - 1)
            init.append(i)
            seen_init[i] = 1
    for a, b in ineq:  # value[a] < value[b]
        greater[a].append(b)
        lesser[b].append(a)
        deg[a] += 1
        deg[b] += 1
        if not seen_init[a]:
            seen_init[a] = 1
            init.append(a)
        if not seen_init[b]:
            seen_init[b] = 1
            init.append(b)

    def propagate(dom, stack):
        inq = bytearray(m)
        dirty = bytearray(b"\x01") * (2 * n)  # units needing a hidden-single scan
        for i in stack:
            inq[i] = 1
        while True:
            while stack:
                i = stack.pop()
                inq[i] = 0
                d = dom[i]
                if not d:
                    return False
                if d & (d - 1) == 0:
                    nd_bit = ~d
                    for p in peers[i]:
                        pd = dom[p]
                        if pd & d:
                            pd &= nd_bit
                            if not pd:
                                return False
                            dom[p] = pd
                            ru, cu = cell_units[p]
                            dirty[ru] = 1
                            dirty[cu] = 1
                            if not inq[p]:
                                inq[p] = 1
                                stack.append(p)
                g = greater[i]
                if g:
                    keep = above[(d & -d).bit_length()]
                    for j in g:
                        jd = dom[j]
                        nj = jd & keep
                        if nj != jd:
                            if not nj:
                                return False
                            dom[j] = nj
                            ru, cu = cell_units[j]
                            dirty[ru] = 1
                            dirty[cu] = 1
                            if not inq[j]:
                                inq[j] = 1
                                stack.append(j)
                le = lesser[i]
                if le:
                    keep = below[d.bit_length()]
                    for j in le:
                        jd = dom[j]
                        nj = jd & keep
                        if nj != jd:
                            if not nj:
                                return False
                            dom[j] = nj
                            ru, cu = cell_units[j]
                            dirty[ru] = 1
                            dirty[cu] = 1
                            if not inq[j]:
                                inq[j] = 1
                                stack.append(j)
            # Hidden singles: a value that fits in only one cell of a
            # row/column must go there.
            changed = False
            for ui in range(2 * n):
                if not dirty[ui]:
                    continue
                dirty[ui] = 0
                unit = units[ui]
                once = 0
                twice = 0
                for i in unit:
                    d = dom[i]
                    twice |= once & d
                    once |= d
                if once != full:
                    return False
                hidden = once & ~twice
                while hidden:
                    bit = hidden & -hidden
                    hidden ^= bit
                    for i in unit:
                        if dom[i] & bit:
                            if dom[i] != bit:
                                dom[i] = bit
                                ru, cu = cell_units[i]
                                dirty[ru] = 1
                                dirty[cu] = 1
                                changed = True
                                if not inq[i]:
                                    inq[i] = 1
                                    stack.append(i)
                            break
            if not changed:
                return True

    def search(dom):
        # Branch on the open cell with fewest candidates (MRV),
        # ties broken by inequality degree.
        best = -1
        bestc = n + 1
        bestdeg = -1
        for i in range(m):
            c = dom[i].bit_count()
            if 1 < c < bestc or (c == bestc and deg[i] > bestdeg):
                if c > 1:
                    best = i
                    bestc = c
                    bestdeg = deg[i]
                    if c == 2 and deg[i] >= 4:
                        break
        if best < 0:
            return dom
        d = dom[best]
        while d:
            bit = d & -d
            d ^= bit
            if not dom[best] & bit:
                continue
            child = dom[:]
            child[best] = bit
            if propagate(child, [best]):
                r = search(child)
                if r is not None:
                    return r
            # This value is impossible here; learn it and re-propagate.
            dom[best] &= ~bit
            if not dom[best]:
                return None
            if not propagate(dom, [best]):
                return None
            if dom[best] & (dom[best] - 1) == 0:
                return search(dom)
        return None

    if not propagate(dom0, init):
        return dom0
    r = search(dom0)
    return r if r is not None else dom0


def run(data):
    it = iter(map(int, data.split()))
    try:
        t = next(it)
    except StopIteration:
        return b""
    out = []
    ap = out.append
    for _ in range(t):
        n = next(it)
        k = next(it)
        grid = [next(it) for _ in range(n * n)]
        ineq = []
        for _ in range(k):
            r1 = next(it); c1 = next(it); r2 = next(it); c2 = next(it)
            ineq.append((r1 * n + c1, r2 * n + c2))
        dom = solve(n, grid, ineq)
        for r in range(n):
            base = r * n
            ap(" ".join(str(dom[base + c].bit_length()) for c in range(n)))
    return ("\n".join(out) + "\n").encode()


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    name = None
    try:
        for f in os.listdir(in_dir):
            if f.endswith(".in"):
                name = f
                break
    except OSError:
        name = None
    if name is None:
        sys.stdout.buffer.write(run(sys.stdin.buffer.read()))
        return
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = fh.read()
    result = run(data)
    try:
        os.makedirs(out_dir, exist_ok=True)
    except OSError:
        pass
    with open(os.path.join(out_dir, name[:-3] + ".out"), "wb") as fh:
        fh.write(result)


if __name__ == "__main__":
    main()
