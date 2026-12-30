"""Uniform arities in the archived test family. Rebuild columns from
the prescribed differences, then eliminate the actual auxiliary names.
"""

from collections import Counter
from functools import lru_cache

from sheets import require, rooted


def make(b, m, k):
    h = b - 1
    s = 2 * h + 1
    first = 3 + s
    names = range(3, first)
    n = 8 + m
    carry = [3] * ((-1 - s * n) % h)
    baseline = Counter([q for q in names for _ in range(n)] + carry)
    edges = [None] * (first + s + 1)
    for j in range(s + 1):
        # Keep the owner's self-loop and reserve room for the chain.
        owner = j + 2 if j else 0
        pad = [v for v in names if v != owner][: h - 1]
        head = first + j
        for parent in [owner] if j else range(3):
            edges[parent] = [parent, head] + pad
        counts = baseline.copy()
        counts.subtract(pad)
        if j == 1:
            counts[3] -= 1
            counts[4] += 1
        elif j == 2:
            counts[4] += m + (k == 4)
            counts[5] -= int(k == 4)
        elif j:
            q = k if j == 3 else 1
            counts[j + 2] += q
            counts[4] -= q
        require(min(counts.values()) > 0, "a chain lost a letter")
        bag = sorted(counts.elements())
        length, rem = divmod(len(bag), h)
        require(length and not rem, "uneven packet")
        # Rows are the columns of a rectangle with h equal strips.
        rows = zip(*(bag[i : i + length] for i in range(0, len(bag), length)))
        end = j if j <= 2 else 0
        for step, row in enumerate(rows, 1):
            if step == length:
                edges[head] = [*row, end]
            else:
                edges.append([*row, end])
                end = len(edges) - 1
    return edges


def eliminate(edges, b, m, k):
    rooted(edges)
    require(all(len(set(row)) == len(row) == b for row in edges), "siblings")
    main = [i for i, row in enumerate(edges) if i in row]
    t = len(main)
    require(main == list(range(t)) and t == 3 + 2 * b - 1, "self-loops")

    @lru_cache(None)
    def expose(j):
        if j < t:
            return Counter([j])
        return sum((expose(a) for a in edges[j]), Counter())

    relations = []
    for i in main:
        v = Counter([i])
        for a in edges[i]:
            v.subtract(expose(a))
        relations.append(v)
    for j in [1, 2]:
        require(relations[j] == relations[0], "reduced stationary pair")
        require(
            Counter(edges[j]) + Counter([0]) == Counter(edges[0]) + Counter([j]),
            "literal stationary pair",
        )
    # Three unit pivots for the R names. The leftover relations are
    # -k(Q3-Q2), then -(Qj-Q2). This also gives the torsion factor.
    for i, j in enumerate([0, 3, 4]):
        require(
            [relations[j][x] for x in range(3)] == [-int(i == x) for x in range(3)], "return pivot"
        )
    minor = 1
    for i in range(5, t):
        d = relations[i].copy()
        d.subtract(relations[0])
        diag = d[4]
        require(
            d == Counter({4: diag, i: -diag}) and diag == (k if i == 5 else 1), "diagonal pivot"
        )
        minor *= diag

    def read(v):
        return v[3], sum(v[x] for x in range(4, t)), v[5] % k

    r0, r1, r2 = (read(relations[j]) for j in [0, 3, 4])

    def diff(a, z):
        return a[0] - z[0], a[1] - z[1], (a[2] - z[2]) % k

    require(diff(r1, r0) == (1, -1, 0) and diff(r2, r0) == (0, -m, 1 % k), "stationary image")
    require(all((x + y - 1) % (b - 1) == 0 for x, y, _ in [r0, r1, r2]), "length")
    return minor


def specimens():
    for b in range(2, 6):
        for x in [0, 1, 2, 3, 5, 11]:
            for k in [1, 4]:
                m = x * (b - 1)
                g = make(b, m, k)
                minor = eliminate(g, b, m, k)
                yield b, m, k, g, minor


def rules():
    yield "arity,m,torsion_order,parent,children"
    for b, m, k, g, _ in specimens():
        for j, r in enumerate(g):
            yield b, m, k, j, " ".join(map(str, r))


def marked():
    yield "arity,m,torsion_order,coordinates,types,minor_abs"
    for b, m, k, g, minor in specimens():
        yield b, m, k, 2 * b - 1, len(g), minor
