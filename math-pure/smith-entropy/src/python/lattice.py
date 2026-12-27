"""Index calculations via primitive dual forms. All finite comparisons use integers."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import gcd, lcm, prod


def unit(dim, pos):
    return tuple(int(i == pos) for i in range(dim))


def bezout(a, b):
    r, s, t, u = 1, 0, 0, 1
    while b:
        q = a // b
        a, b, r, s, t, u = b, a % b, t, u, r - q * t, s - q * u
    sign = 1 if a > 0 else -1
    return abs(a), sign * r, sign * s


def dot(f, v):
    return sum(a * b for a, b in zip(f, v, strict=True))


def impose(forms, v):
    """Intersect a free module of row forms with the condition f(v)=0."""
    def combine(a, f, b, g):
        return tuple(a * x + b * y for x, y in zip(f, g, strict=True))

    kernel = []
    lead = None
    for g in forms:
        b = dot(g, v)
        if b == 0:
            kernel.append(g)
        elif lead is None:
            lead = g
        else:
            a = dot(lead, v)
            d, x, y = bezout(a, b)
            # The two-by-two basis change has determinant one.
            assert d > 0 and x * a + y * b == d
            kernel.append(combine(-b // d, lead, a // d, g))
            lead = combine(x, lead, y, g)
    assert all(dot(f, v) == 0 for f in kernel)
    return kernel


def det(matrix):
    """Laplace expansion on small test matrices. Transposing preserves det."""
    if not matrix:
        return 1
    return sum((-1)**i * a * det([row[:i] + row[i+1:] for row in matrix[1:]])
               for i, a in enumerate(matrix[0]) if a)


def minor_gcd(columns, rank):
    if not rank:
        return 1
    result = 0
    for block in combinations(columns, rank):
        for positions in combinations(range(len(block[0])), rank):
            minor = [[v[i] for i in positions] for v in block]
            result = gcd(result, det(minor))
            if result == 1:
                return 1
    return result


def initial(p, q, factors, rows, mirror):
    """Also try (1,1),(d,0) in place of (1,1),(0,d) on every coupled block."""
    n = p + q
    dim = n * len(rows)
    for j, label in enumerate(rows):
        offset = j * n
        for i in range(n):
            side = 'U' if i < p else 'W'
            if label not in (side, 'V'):
                continue
            index = i if i < p else i - p
            if index >= len(factors) or label == 'V':
                yield unit(dim, offset + i)
            elif (side == 'U') == mirror:
                yield unit(dim, offset + p + index)
            else:
                a = list(unit(dim, offset + index))
                a[offset + index] = factors[index]
                a[offset + p + index] = -1
                yield tuple(a)


def jumps(p, q, factors, rows, columns, mirror=False):
    n, m = p + q, len(rows)
    forms = [unit(m * n, s) for s in range(m * n)]
    for v in initial(p, q, factors, rows, mirror):
        forms = impose(forms, v)
    trace = []
    for c in columns:
        gens = [tuple(a * t for a in c for t in unit(n, i)) for i in range(n)]
        image = [tuple(dot(f, v) for f in forms) for v in gens]
        old = len(forms)
        for v in gens:
            forms = impose(forms, v)
        gain = old - len(forms)
        index = minor_gcd(image, gain)
        assert index > 0
        trace.append((index, gain))
    if forms:
        raise ValueError("incomplete list")
    return tuple(trace)


def flag(rows, columns, side):
    m = len(rows)
    basis = [unit(m, j) for j, x in enumerate(rows) if x in (side, 'V')]
    picked = []
    for i, c in enumerate(columns):
        if len(basis) < m and minor_gcd(basis + [c], len(basis) + 1):
            basis.append(c)
            picked.append(i)
    if len(basis) != m:
        raise ValueError("incomplete list")
    volume = abs(det(basis))
    assert volume
    weights = [[0] * len(columns) for _ in rows]
    normalizer = 0
    for perm in permutations(range(m)):
        w = prod(v[j] for v, j in zip(basis, perm))
        normalizer += abs(w)
        for i, j in zip(reversed(picked), reversed(perm)):
            weights[j][i] += abs(w)
    assert normalizer >= volume
    return set(picked), volume, normalizer, [[Q(t, normalizer) for t in row] for row in weights]


def price_gap(p, q, order, rows, columns, trace, transport):
    """Return the sign of price minus cost minus claimed uniform improvement.

    Multiply the log expression by 2N, clear all rational coefficients by a
    positive integer, and compare two integer products. No rounding at equality.
    """
    n = p + q
    theta, other = Q(p, n), Q(q, n)
    a = rows.count("U") + rows.count("W")
    coeff = {}

    def add(x, weight):
        if x > 0 and weight:
            coeff[x] = coeff.get(x, 0) + weight

    add(order, a)
    add(theta, 2 * p * a)
    add(other, 2 * q * a)
    add(prod(index for index, _ in trace), -2)
    for j, label in enumerate(rows):
        d = {'0': 0, 'U': theta, 'W': other, 'V': 1}[label]
        add(d, -2 * n * d)
        assert sum(transport[j]) == 1 - d
        for i, t in enumerate(transport[j]):
            assert t >= 0 and (not t or columns[i][j])
            add(t, -2 * n * t)
            add(abs(columns[i][j]), 2 * n * t)
    for i, (_, gain) in enumerate(trace):
        assert sum(row[i] for row in transport) == Q(gain, n)
    multiple = lcm(*(v.denominator for v in coeff.values()))
    lhs = rhs = 1
    for base, c in coeff.items():
        k = int(multiple * c)
        lo, hi = base.numerator, base.denominator
        if k < 0:
            lo, hi = hi, lo
        lhs *= lo**abs(k)
        rhs *= hi**abs(k)
    return (lhs > rhs) - (lhs < rhs)


def cap(p, q):
    return (p + q)**(2 * (p + q)) // (p**(2 * p) * q**(2 * q))


def check_chain(p, q, factors, rows, columns):
    order = prod(factors)
    trace = jumps(p, q, factors, rows, columns)
    assert jumps(p, q, factors, rows, columns, True) == trace
    left, x, sx, a = flag(rows, columns, 'U')
    right, y, sy, b = flag(rows, columns, 'W')
    excess = len(left & right) - rows.count('0')
    assert 0 <= excess <= min(rows.count('U'), rows.count('W'))
    assert prod(i for i, _ in trace) == order**excess * x**p * y**q
    for i, (_, gain) in enumerate(trace):
        assert gain == p * (i in left) + q * (i in right)
    t = [[(p * u + q * v) / (p + q) for u, v in zip(l, r)] for l, r in zip(a, b)]
    sign = price_gap(p, q, order, rows, columns, trace, t)
    assert sign >= 0
    if rows == 'UW' and columns == [(1, 1)]:
        assert sign == 0
    return trace, (x, y, sx, sy), t
