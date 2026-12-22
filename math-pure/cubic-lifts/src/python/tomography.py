"""Integer-only reconstruction for a labelled short cubic.

All coordinates are in increasing power order. The last p**(e-1)
coefficients of the zero-padded basis are never acquired.
"""

from dataclasses import dataclass
from functools import reduce
from math import isqrt
from operator import xor


class NoPair(ValueError):
    """The supplied reduction and direction give fewer than two usable marks."""


class Inconsistent(ValueError):
    """The record fails a necessary condition or the exact forward check."""


@dataclass(frozen=True)
class Mark:
    x: int
    y: int
    base: int
    bend: int


def validate(p, e, a, b):
    if any(type(x) is not int for x in (p, e, a, b)):
        raise ValueError("All parameters must be integers")
    if p < 5 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("Use a prime at least five")
    if e < 2:
        raise ValueError("Use depth at least two")
    if not (0 <= a < p and 0 <= b < p):
        raise ValueError("Use the two least nonnegative residues")
    if (4*a**3+27*b*b) % p == 0:
        raise ValueError("The reduction is singular")


def ordinates(q):
    roots = [[] for _ in range(q)]
    for y in range(q):
        roots[y*y % q].append(y)
    return roots


def all_points(q, A, B):
    roots = ordinates(q)
    for x in range(q):
        for y in roots[(x**3+A*x+B) % q]:
            yield x, y


def profile(q, A, B, u, v):
    counts = [0]*q
    for x, y in all_points(q, A, B):
        counts[(u*x+v*y) % q] += 1
    return tuple(counts)


def basis(p, counts):
    """Eliminate the last entry in each p-term block, without floating point."""
    if len(counts) % p:
        raise ValueError("Incomplete block")
    h = len(counts)//p
    end = len(counts)-h
    return tuple(counts[i]-counts[end+i % h] for i in range(end))


def observe(p, e, A, B, m):
    validate(p, e, A % p, B % p)
    return basis(p, profile(p**e, A, B, -m, 1))


def choose(p, a, b):
    """Stop at the first repeated smaller representative of an opposite pair."""
    validate(p, 2, a, b)
    # A linear-size inverse table suffices, since p is prime.
    inv = [0, 1]
    for i in range(2, p):
        inv.append((-(p//i)*inv[p % i]) % p)
    roots = ordinates(p)
    seen = set()
    for x in range(p):
        ys = roots[(x**3+a*x+b) % p]
        if not ys or not ys[0]:
            continue
        m = (3*x*x+a)*inv[2*ys[0] % p] % p
        if not m or (3*x-m*m) % p == 0:
            continue
        m = min(m, p-m)
        if m in seen:
            return m
        seen.add(m)
    raise NoPair("No nonzero slope with two ordinary abscissae")


def marks(p, a, b, m):
    """Two distinct ordinary abscissae for a selected finite slope, if available."""
    validate(p, 2, a, b)
    by_x = {}
    for x, y in all_points(p, a, b):
        bend = (3*x-m*m) % p
        if bend and (3*x*x+a-2*m*y) % p == 0:
            by_x.setdefault(x, Mark(x, y, (y-m*x) % p, bend))
    if len(by_x) < 2:
        raise NoPair("This direction has fewer than two ordinary abscissae")
    return tuple(list(by_x.values())[:2])


def width(n):
    return (n-1).bit_length()


def label(p, e, block, slot):
    """Pack slot bits first, starting at the least significant end."""
    d, ell = width(p), width(p**(e-2))
    shifted = 0 if not ell else (block >> 1) | (((block ^ (block >> 1)) & 1) << (ell-1))
    tag = shifted if slot == 0 else block ^ shifted if slot == 1 else block
    # XOR of 0,...,p-1 for p odd.
    adjust = p-1 if p % 4 == 1 else p
    return (tag << d) | (slot ^ adjust)


def sketch(p, e, base, coordinates):
    """Fixed binary linear mask. Access only the p-1 supplied entries per block."""
    h = p**(e-1)
    return reduce(xor, (label(p, e, r, j)
                        for r in range(p**(e-2)) for j in range(p-1)
                        if coordinates[base+p*r+h*j] % 2), 0)


def read_label(p, e, base, record):
    adjust = p-1 if p % 4 == 1 else p
    slot = (record & ((1 << width(p))-1)) ^ adjust
    if slot < p:
        for r in range(p**(e-2)):
            if label(p, e, r, slot) == record:
                return base + p*r + p**(e-1)*slot
    raise Inconsistent("Unused binary label")


def locate(p, e, base, coordinates):
    """Independently apply the maximum or mean rule to the centred blocks."""
    h = p**(e-1)
    active = []
    for low in range(base, h, p):
        row = [coordinates[low+h*j] for j in range(p-1)] + [0]
        if any(row):
            active.append((low, row))
    if len(active) != 1:
        raise Inconsistent("Expected exactly one varying block at this mark")
    low, row = active[0]
    total, top = sum(row), max(row)
    hits = [j for j, v in enumerate(row) if (p*v == total if e % 2 else v == top)]
    if len(hits) != 1:
        raise Inconsistent("No unique critical position")
    return low + h*hits[0]


def disc(A, B, m, t):
    b, j, f = -m*m, A-2*m*t, B-t*t
    return b*b*j*j-4*j**3-4*b**3*f-27*f*f+18*b*j*f


def recover(p, e, a, b, m, pair, heights):
    """Lift the two discriminant equations from precision p to p**e."""
    A, B = a, b
    x, y = (mark.x for mark in pair)
    history = []
    for k in range(1, e):
        h = p**k
        residuals, rhs = [], []
        for mark, t in zip(pair, heights, strict=True):
            z = disc(A, B, m, t) % (p*h)
            if z % h:
                raise Inconsistent("Residual is nonzero at an earlier digit")
            residuals.append(z//h)
            rhs.append(-(z//h)*pow(-4*mark.bend**3, -1, p) % p)
        da = (rhs[0]-rhs[1])*pow(x-y, -1, p) % p
        db = (rhs[0]-x*da) % p
        A, B = A+h*da, B+h*db
        history.append((tuple(residuals), tuple(rhs), (da, db), (A, B)))
    return (A, B), history


def decode(p, e, a, b, m, coordinates):
    """Return coefficients and trace only after a fresh forward computation."""
    validate(p, e, a, b)
    if type(m) is not int:
        raise ValueError("Supply an integer slope")
    m %= p**e
    pair = marks(p, a, b, m)
    data = tuple(coordinates)
    if len(data) != (p-1)*p**(e-1) or any(type(z) is not int for z in data):
        raise Inconsistent("Wrong dimension or nonintegral coordinate")
    record = tuple(sketch(p, e, w.base, data) for w in pair)
    heights = tuple(read_label(p, e, w.base, z) for w, z in zip(pair, record, strict=True))
    if heights != tuple(locate(p, e, w.base, data) for w in pair):
        raise Inconsistent("Parity and count readings disagree")
    candidate, history = recover(p, e, a, b, m, pair, heights)
    if observe(p, e, *candidate, m) != data:
        raise Inconsistent("Forward comparison failed")
    return candidate, pair, record, heights, history
