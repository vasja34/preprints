"""Exact calculations for binary cards, sign tests and signed readings.

Matrices are packed row by row. Bit (k*i+j) belongs to row i, column j.
The trace pairing uses transposed bits on one side. Returned lengths are
squared unless the name explicitly says otherwise.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product


def check(condition, reason):
    """Keep checks live even when the interpreter uses -O."""
    if not condition:
        raise ValueError(reason)


def bits(k, m):
    check(isinstance(k, int) and 1 <= k <= 4, "calculator orders are 1 through 4")
    check(isinstance(m, int) and 0 <= m < 1 << (k * k), "matrix bits out of range")
    return m


def parity(x):
    return x.bit_count() & 1


def rows(k, m):
    return [(m >> (k * i)) & ((1 << k) - 1) for i in range(k)]


def pack(k, vectors):
    return sum(row << (k * i) for i, row in enumerate(vectors))


def columns(k, vectors):
    cols = tuple(vectors)
    check(len(cols) == k and all(0 <= a < 1 << k for a in cols), "bad columns")
    return transpose(k, pack(k, cols))


def transpose(k, a):
    return sum(((a >> (k*i+j)) & 1) << (k*j+i) for i in range(k) for j in range(k))


def apply(k, a, x):
    return sum(parity(r & x) << i for i, r in enumerate(rows(k, a)))


def compose(k, a, b):
    return columns(k, (apply(k, a, x) for x in rows(k, transpose(k, b))))


def identity(k):
    return sum(1 << (i*(k+1)) for i in range(k))


def rank(k, m):
    """Gauss elimination from the highest nonzero column of each row."""
    span = {}
    for x in rows(k, m):
        while x:
            i = x.bit_length() - 1
            if i not in span:
                span[i] = x
                break
            x ^= span[i]
    return len(span)


def inverse(k, a):
    """Eliminate on the left of an augmented matrix."""
    bits(k, a)
    work = [r | (1 << (k+i)) for i, r in enumerate(rows(k, a))]
    for j in range(k):
        i = next((z for z in range(j, k) if work[z] >> j & 1), None)
        check(i is not None, "partner shift is singular")
        work[j], work[i] = work[i], work[j]
        for i in range(k):
            if i != j and (work[i] >> j & 1):
                work[i] ^= work[j]
    result = pack(k, (r >> k for r in work))
    check(compose(k, a, result) == compose(k, result, a) == identity(k), "inverse")
    return result


def dyad(k, u, v):
    return pack(k, (v if u >> j & 1 else 0 for j in range(k)))


@lru_cache(None)
def edges(k, projections=False):
    return tuple(dyad(k, u, v) for u, v in product(range(1, 1 << k), repeat=2)
                 if not projections or parity(u & v))


def trace(k, a, b):
    return parity(transpose(k, a) & b)


def partner_pairs(k, t):
    """Choose the lesser packed label first, or reject an invalid shift."""
    inverse(k, t)
    return ((a, a ^ t) for a in range(1 << (k*k)) if a < a ^ t)


def ruler(k, a, b, radius=1):
    bits(k, a)
    bits(k, b)
    r = Fraction(radius)
    check(r > 0, "radius must be positive")
    return 2 * r * r * rank(k, a ^ b) / k


def question(k, a, x, y):
    bits(k, a)
    check(0 <= x < 1 << k and 0 <= y < 1 << k, "word out of range")
    return x ^ apply(k, a, y)


def plane(s, *distances):
    """Return the decision, both signed readings and a usable squared residual."""
    check(len(distances) == 4, "supply both ends of both axes")
    s = Fraction(s)
    ds = tuple(map(Fraction, distances))
    check(min((s, *ds)) >= 0, "negative squared input")
    replies = tuple((s + 1 - v) / 2 for v in ds)
    if any(replies[i] + replies[i+1] != 0 for i in (0, 2)):
        return "unbalanced", replies, None
    residual = s - replies[0]**2 - replies[2]**2
    check(residual >= 0, "negative residual after balance")
    return ("inside" if not residual else "outside"), replies, residual


def threshold(radius, tau):
    radius, tau = Fraction(radius), Fraction(tau)
    check(min(radius, tau) > 0, "positive radius and tolerance required")
    return 1 + (2 * radius**2) // tau**2


def factor(k, m=2):
    n = 1 << k
    check(2 <= m <= n and m & (m-1) == 0, "invalid family size")
    return Fraction(2*m*(n-1), n*(m-1)+m)


def field(k):
    """Multiplication by each polynomial in the chosen binary quotient."""
    bits(k, 0)
    poly = [0, 3, 7, 11, 19][k]

    def reduce_poly(z):
        while z.bit_length() > k:
            z ^= poly << (z.bit_length()-1-k)
        return z

    return tuple(columns(k, (reduce_poly(t << i) for i in range(k))) for t in range(1 << k))


def closed(elements):
    return 0 in elements and all((x ^ y) in elements for x in elements for y in elements)


def family(k, shifts):
    """Always return the cap multiplier for legal input. Equality needs an extra check."""
    distinct = {bits(k, t) for t in shifts} | {0}
    check(len(distinct) >= 2 and closed(distinct), "nontrivial additive set required")
    reciprocal = {inverse(k, t) for t in distinct if t} | {0}
    return factor(k, len(distinct)), reciprocal if closed(reciprocal) else None


def sharp(k, shifts):
    """Return masks and a denominator for squared distances, as in the family theorem.

    The entries at A are (1 - 2*parity(mask & A)) / (2*sqrt(denominator)).
    The masks implement tr(P U A), without a rounded vector calculation.
    """
    shifts = set(shifts) | {0}
    bound, inv = family(k, shifts)
    check(inv is not None, "the general equality construction needs additive inverses as a set")
    n, m = 1 << k, len(shifts)
    beta = n * ((m-1)*n + m) // 8
    masks = [transpose(k, compose(k, p, u)) for u in sorted(inv - {0})
             for p in edges(k, True)]
    return bound, masks, beta


def changes(masks, a):
    return sum(parity(f & a) for f in masks)


def audit_recording(k, t, recording, cap=1):
    """Audit explicit rational coordinates and return the first minimum and the mean."""
    check(k in (1, 2, 3), "explicit vector calculator limited to orders 1 through 3")
    pairs = partner_pairs(k, t)
    g = 1 << (k*k)
    check(len(recording) == g, "one record per card required")
    f = [tuple(map(Fraction, row)) for row in recording]
    check(len({len(row) for row in f}) == 1, "inconsistent vector sizes")
    cap = Fraction(cap)
    check(cap >= 0, "negative cap")

    def sq(a, b):
        return sum(((x-y)**2 for x, y in zip(f[a], f[b], strict=True)), Fraction())

    for a in range(g):
        for x in edges(k):
            b = a ^ x
            if a < b and sq(a, b) > cap:
                raise ValueError(f"cap exceeded on {a} to {b}")
    entries = [(sq(a, b), a, b) for a, b in pairs]
    mean = sum(v for v, _, _ in entries) / len(entries)
    check(mean <= factor(k)*cap, "matching comparison")
    return min(entries), mean


# The two lists are read directly from the seven rows printed in the paper.
ROWS = (
    (1, 4, 2, 6, 5, 3, 7),
    (3, 1, 4, 5, 2, 7, 6),
    (6, 7, 3, 4, 1, 5, 2),
    (7, 3, 1, 2, 4, 6, 5),
    (4, 2, 5, 7, 6, 1, 3),
    (5, 6, 7, 1, 3, 2, 4),
    (2, 5, 6, 3, 7, 4, 1),
)
SHIFTS = tuple(columns(3, c) for c in [(2, 4, 3), (4, 3, 6), (6, 7, 5)])


def certificates():
    short, signs = [], []
    for u, (a, b, c, d, e, f, g) in enumerate(ROWS, 1):
        short.extend(transpose(3, dyad(3, u, j)) for j in (a, a, b, c, d))
        signs.extend(transpose(3, dyad(3, u, j)) for j in (b, c, d)*3 + (e, f, g)*2)
    return short, signs

# Each column gives the integer weight of one mask before recoding.
FOUR_WEIGHTS = (
    (1,0,3,0,3,0,3,2,3,0,1,0,1,4,1),
    (1,0,15,0,15,0,15,14,15,0,1,0,1,28,1),
    (2,2,1,0,1,0,2,0,2,2,3,0,3,2,2),
    (17,17,1,0,1,0,17,0,17,17,18,0,18,17,17),
)
FOUR_SHIFTS = (identity(4), columns(4,[2,4,8,3]), columns(4,[3,6,12,11]))
FOUR_OTHERS = (columns(4,[6,12,11,5]), columns(4,[7,14,15,13]))


@lru_cache(maxsize=1)
def four_rows():
    """The fifteen cyclic changes of coordinates, evaluated on all 16 words."""
    seq = [1]
    for _ in range(14):
        seq.append(apply(4, FOUR_SHIFTS[1], seq[-1]))
    check(set(seq)==set(range(1,16)) and apply(4,FOUR_SHIFTS[1],seq[-1])==1,
          "the cycle must close at length 15")
    rows = {}
    for i,u in enumerate(seq):
        def lookup(y):
            rotated = seq[(seq.index(y)-i)%15] if y else 0
            return tuple(sum(w*parity(mask & rotated) for mask,w in enumerate(ws,1))
                         for ws in FOUR_WEIGHTS)
        rows[u] = tuple(lookup(y) for y in range(16))
    return rows


def four_values(a):
    """Return all character charges at one row-packed matrix of order four."""
    bits(4, a)
    cols = rows(4, transpose(4, a))
    images = [0]
    for col in cols:
        images += [x ^ col for x in images]
    x,y,z,extra = (parity(mask & a) for mask in FOUR_DOTS)
    h, l = x, y+z
    first = second = mean = floor = 0
    for u,table in four_rows().items():
        i,j,k,t = table[images[u]]
        first += i
        second += j
        mean += k
        floor += t
    check((second-first)%12 == 0, "nonintegral trial")
    return (h,l,first-48*(h+l),second-216*h-240*l,(second-first)//12-14*h-16*l,
            mean,floor+30*extra)


FOUR_DOTS = tuple(transpose(4,m) for m in FOUR_SHIFTS + FOUR_OTHERS[1:])
