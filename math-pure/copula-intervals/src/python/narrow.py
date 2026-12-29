"""Coherent interval of width one. All witness arithmetic uses twice the mass."""
from itertools import combinations, product

VERTICES = (0, 1, 2, 3, 5, 6, 4)
EDGES = ((0, 3), (0, 1), (3, 4), (4, 5), (5, 6), (3, 5),
         (1, 6), (1, 2), (0, 2), (2, 6), (0, 4))
MATCHED = {(3, 5), (2, 6), (0, 4)}


def incidence(v):
    return [e for e in EDGES if v in e]


def plans():
    # Horizontal anchor columns are indexed from zero. Delay the right
    # anchors of a matched group until its last comparison has taken place.
    left, right = {}, {}
    rows, cols, vertical = {}, {}, {}
    xs, ys = [], []
    for v in VERTICES:
        q = incidence(v)
        d = len(q) - int(q[-1] in MATCHED)
        assert not MATCHED.intersection(q[:d])
        for j, e in enumerate(q[:d]):
            left.setdefault(e, []).append((v, j))
        right.setdefault(q[-1], []).extend((v, j) for j in range(d, 2*d))
    for e in EDGES:
        xs.extend(left.get(e, ()))
        vertical[e] = len(xs)
        xs.extend([None, None])
        xs.extend(right.get(e, ()))
    for i, c in enumerate(xs):
        if c is not None:
            cols[c] = i
    for v in VERTICES:
        q = incidence(v)
        d = len(q) - int(q[-1] in MATCHED)
        ys.extend(e for e in q if VERTICES.index(next(i for i in e if i != v)) > VERTICES.index(v))
        rows[v] = len(ys)
        ys.extend([None] * (2*d))
        ys.extend(e for e in q if VERTICES.index(next(i for i in e if i != v)) < VERTICES.index(v))
    assert len(ys) == len(xs) == 54
    # Check visibility independently of the placement of anchors.
    for k, e in enumerate(EDGES):
        a, b = sorted(VERTICES.index(v) for v in e)
        for v in VERTICES[a+1:b]:
            indices = [EDGES.index(g) for g in incidence(v)]
            assert k < min(indices) or k > max(indices)
    layers = []
    for v in VERTICES:
        q = incidence(v)
        d = len(q) - int(q[-1] in MATCHED)
        for j, e in enumerate(q[:d]):
            layers.append((rows[v]+d-1-j, rows[v]+d+j, cols[v, j], cols[v, 2*d-1-j], e, False))
    for e in EDGES:
        a, b = [i for i, row in enumerate(ys) if row == e]
        c = vertical[e]
        layers.append((a, b, c, c+1, e, e not in MATCHED))
    return layers


def covers():
    # All solutions in nonnegative half-units, without using vertex symmetry.
    def rec(i, demand, weights):
        if i == len(EDGES):
            if not any(demand):
                yield dict(zip(EDGES, weights))
            return
        a, b = EDGES[i]
        for x in range(min(demand[a], demand[b])+1):
            nxt = demand.copy()
            nxt[a] -= x
            nxt[b] -= x
            if all(not d or any(j in e for e in EDGES[i+1:]) for j, d in enumerate(nxt)):
                yield from rec(i+1, nxt, weights + [x])
    return list(rec(0, [2]*7, []))


def table(layers, w):
    n = 2*len(layers)
    t = [[0]*(n+1) for _ in range(n+1)]
    for a, b, c, d, e, rev in layers:
        x = 2-w[e] if rev else w[e]
        t[a+1][c+1] = t[b+1][d+1] = x
        t[a+1][d+1] = t[b+1][c+1] = 2-x
    for i in range(1, n+1):
        for j in range(1, n+1):
            t[i][j] += t[i-1][j] + t[i][j-1] - t[i-1][j-1]
    assert all(t[i][n] == t[n][i] == 2*i for i in range(n+1))
    return t


def envelopes(tables):
    lo = [[min(v) for v in zip(*r)] for r in zip(*tables)]
    hi = [[max(v) for v in zip(*r)] for r in zip(*tables)]
    if not all(x%2 == y%2 == 0 and y-x <= 2
               for a, b in zip(lo, hi) for x, y in zip(a,b)):
        return None
    return ([[x//2 for x in r] for r in z] for z in [lo,hi])


def volume(f, i, j, k, l):
    return f[i][k] + f[j][l] - f[i][l] - f[j][k]


def parity(lo, hi):
    """Eliminate the cells in every rectangle of maximum volume zero, mod 2."""
    n = len(lo)-1
    z = set()
    ids = {}
    for i, j in product(range(n+1), repeat=2):
        if lo[i][j] != hi[i][j]:
            ids[i, j] = len(ids) + 1
    for i, j in combinations(range(n+1), 2):
        diff = [lo[i][l] - hi[j][l] for l in range(n+1)]
        for k in range(n):
            for l in range(n,k,-1):
                if diff[l] == hi[i][k]-lo[j][k]:
                    z.update(product(range(i,j), range(k,l)))
                    break
    basis = {}
    for i, j in sorted(z):
        v = 0
        for p, q in product((i, i+1), (j, j+1)):
            if (p,q) in ids:
                v ^= 1 << ids[p,q]
            else:
                v ^= lo[p][q] & 1
        while v:
            k = v.bit_length()-1
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return n,len(ids),len(z),len(basis),0 in basis


def run():
    weights = covers()
    assert all(max(w[e] for w in weights) == 2 for e in EDGES)
    l = plans()
    lo, hi = envelopes([table(l, w) for w in weights])
    result = parity(lo, hi)
    print(len(weights), result)
    assert result[-1]


if __name__ == '__main__':
    run()
