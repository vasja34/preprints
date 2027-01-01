"""Recover both inclusions from the return trees. Only Python integers are used."""
from collections import defaultdict
import csv
from itertools import product
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so that every certificate is checked.")

DATA = Path(__file__).resolve().parents[1] / "data"
ZERO = (0, 0, 0, 0)
ID = (1, 0, 0, 1)
UNITS = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))


def add(*args):
    return tuple(map(sum, zip(*args, strict=True)))


def scale(k, x):
    return tuple(k * t for t in x)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def adj(x):
    a, b, c, d = x
    return (d, -b, -c, a)


def scalar(x):
    return x == scale(x[0], ID)


def read(name):
    with (DATA / (name + ".csv")).open(encoding="utf8") as f:
        yield from csv.DictReader(f)


def tables():
    graphs = defaultdict(list)
    for r in read("tables"):
        g = graphs[int(r["id"]), r["version"]]
        assert len(g) == int(r["type"])
        g.append(tuple(int(r[k]) for k in ("child_1", "child_2", "merged_type")))
    return graphs


def small(comb_shape):
    first = [(1, 3), (2, 4), (0, 5)] if comb_shape else [(1, 3), (0, 2), (5, 4)]
    return [(0, 6), (1, 6), (2, 11), (3, 11)] + first + [
        (0, 1), (2, 3), (2, 3), (8, 9), (7, 10)]


def connected(edges):
    rev = [[] for _ in edges]
    for i, row in enumerate(edges):
        for j in row:
            assert 0 <= j < len(edges)
            rev[j].append(i)
    for graph in (edges, rev):
        seen, stack = {0}, [0]
        while stack:
            for v in graph[stack.pop()]:
                if v not in seen:
                    stack.append(v)
                    seen.add(v)
        assert len(seen) == len(edges)


def check_copy(old, extended):
    # The copied children depend only on q(v), and applying q gives the old row.
    edges = [row[:2] for row in extended]
    connected(edges)
    q = [row[2] for row in extended]
    assert q[:len(old)] == list(range(len(old)))
    for v, (x, y) in enumerate(edges):
        assert x != y and (x, y) == edges[q[v]]
        assert (q[x], q[y]) == old[q[v]]


def relation(edges, periods):
    """Reconstruct U from primed arrivals and output (y Phi + (y-1) I) U^-1."""
    connected(edges)
    roots = [edges[0][1], edges[2][1]]
    assert edges[:4] == [(i, roots[i//2]) for i in range(4)]
    weights = defaultdict(lambda: [0]*4)
    counts = [[0, 0] for _ in range(4)]
    for col, root in enumerate(roots):
        active = {root: 1}
        for depth in range(len(edges)+1):
            nxt = defaultdict(int)
            for v, n in active.items():
                if v < 4:
                    counts[v][col] += n
                    weights[depth+1][2*(v//2)+col] += n
                else:
                    for x in edges[v]:
                        nxt[x] += n
            if not nxt:
                break
            active = nxt
        else:
            raise ValueError("cycle in the cut graph")
    u = tuple(counts[1]+counts[3])
    assert mul(u, adj(u)) == ID and min(u) > 0
    for i, m in enumerate(periods):
        assert counts[2*i] == [(m-1)*n for n in counts[2*i+1]]
    weights[0] = scale(-1, ID)
    weights[1] = add(weights[1], ID)
    return [mul(weights[i], adj(u)) for i in range(max(weights)+1)]


def shift(poly):
    """Coefficients at y=1, in increasing powers of z=y-1."""
    return [add(*(scale(comb(i, j), poly[i]) for i in range(j, len(poly))))
            for j in range(len(poly))]


def divide(poly, exponent):
    """Exact monic division by 1+y^exponent. Fail on any remainder."""
    work = poly.copy()
    for i in range(len(work)-1, exponent-1, -1):
        work[i-exponent] = add(work[i-exponent], scale(-1, work[i]))
    assert all(t == ZERO for t in work[:exponent])
    return work[exponent:]


def specialize(a, lengths):
    """Return exact lower generators by cancelling the common scalar pole."""
    d = a[0][0]
    assert d == 2**sum(lengths)
    generators = [ID] + [mul(a[0], u) for u in UNITS]
    for j in range(1, len(lengths)+1):
        divisor = 2**sum(lengths[j-1:])
        assert all(x % divisor == 0 for v in a[:j] for x in v)
        q = [tuple(x//divisor for x in adj(v)) for v in a[:j]]
        def convolution(left, right, n):
            return add(*(mul(x, right[n-i]) for i, x in enumerate(left)
                         if 0 <= n-i < len(right)))
        x = [convolution(a,q,i) for i in range(len(a)+j-1)]
        y = [convolution(q,a,i) for i in range(len(a)+j-1)]
        assert x[:j] == y[:j] and all(scalar(v) for v in x[:j])
        x, y = x[j:], y[j:]
        for i in range(len(x)+len(a)-1):
            assert convolution(x,a,i) == convolution(a,y,i)
        generators.append(x[0])
    return generators


def project_kernel(matrix, bits):
    """Diagonalize over Z/(2^bits). Carry the first four rows of the change of variables."""
    m = 1 << bits
    a = [[v % m for v in row] for row in matrix]
    n = len(a[0])
    proj = list(UNITS) + [ZERO]*(n-4)
    rank = 0
    generators = []
    for k in range(min(len(a), n)):
        p = min(((v & -v, i, j) for i in range(k, len(a))
                 for j, v in enumerate(a[i][k:], k) if v), default=None)
        if p is None:
            break
        d, i, j = p
        a[k], a[i] = a[i], a[k]
        for row in a:
            row[k], row[j] = row[j], row[k]
        proj[k], proj[j] = proj[j], proj[k]
        unit = pow(a[k][k]//d, -1, m)
        a[k] = [v*unit % m for v in a[k]]
        assert a[k][k] == d
        for i in range(k+1, len(a)):
            assert a[i][k] % d == 0
            c = a[i][k]//d
            if c:
                a[i] = [(x-c*y) % m for x, y in zip(a[i], a[k], strict=True)]
        for j in range(k+1, n):
            assert a[k][j] % d == 0
            c = a[k][j]//d
            if c:
                proj[j] = tuple((x-c*y) % m for x, y in zip(proj[j], proj[k], strict=True))
                a[k][j] = 0
        generators.append(scale(m//d, proj[k]))
        rank += 1
    return generators + proj[rank:]


def upper(a, bits, order):
    # X and Y have independent coefficients. Take XA-AY through z^(order-1).
    rows = [[0]*(8*order) for _ in range(4*order)]
    for k in range(order):
        for i, v in enumerate(a[:order-k]):
            for j, u in enumerate(UNITS):
                for r, (x, y) in enumerate(zip(mul(u,v),mul(v,u),strict=True)):
                    rows[4*(k+i)+r][8*k+j] = x
                    rows[4*(k+i)+r][8*k+4+j] = -y
    return project_kernel(rows, bits)


def span(generators, periods):
    mod = tuple(m for m in periods for _ in range(2))
    values = {ZERO}
    for g in generators:
        if tuple(t % m for t,m in zip(g,mod,strict=True)) in values:
            continue
        frontier = values
        while frontier:
            frontier = {tuple((x+y)%m for x,y,m in zip(v,g,mod,strict=True))
                        for v in frontier} - values
            values = values | frontier
    return values


def expected():
    return {((w+4*t)%16, 4*y, 16*z, w) for w,t,y,z in product(range(64),range(4),range(4),range(4))}


def both(edges, exponent):
    periods = (16, 64)
    raw = relation(edges, periods)
    a = shift(divide(raw, exponent))
    assert a[0] == (8,0,0,32)
    lower = span(specialize(a, (1,1,1)), periods)
    for bits, length, bound in [(14,3,16384),(7,4,8192),(8,4,4096)]:
        possible = span(upper(shift(raw),bits,length),periods)
        assert lower <= possible and len(possible) == bound
        print(f"Upper test at {bits} bits and {length} terms: {bound} candidates.")
    ceiling = span(upper(shift(raw), 14, 9), periods)
    assert lower == ceiling == expected(), (len(lower),len(ceiling))
    return lower


def mini(comb_shape):
    a = shift(relation(small(comb_shape),(2,2)))
    assert a[0] == (2,0,0,2)
    target = (0,1,1,int(not comb_shape))
    image = span(specialize(a,(1,)),(2,2))
    assert image == span(upper(a, 5, 4),(2,2)) == span([ID,target],(2,2))
    return image


def verify():
    g = tables()
    for i, exp in [(256,5),(973,4)]:
        edges = [row[:2] for row in g[i,"original"]]
        if i == 973:
            check_copy(edges,g[i,"distinct"])
        actions = both(edges,exp)
        print(f"Case {i}: exact lower = projected upper = target, {len(actions)} residues.")
    for state in [False,True]:
        print("Twelve types, comb",state,"swap", (0,1,1,0) in mini(state))


if __name__ == "__main__":
    verify()
