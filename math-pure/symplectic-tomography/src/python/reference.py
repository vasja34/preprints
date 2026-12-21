"""Reproduce the triangular reconstruction from exactly the observations bought.

The rational experiment starts *after* converting the probabilities. A
cosine is represented by its sign and square. Only the numerical experiment
uses the normal cdf, inverse cdf, or trigonometry. No third-party modules.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import acos, cos, isfinite, isqrt, pi, sin, sqrt
from random import Random
from statistics import NormalDist
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificates import dot, identity, mul, transpose

SEED = 814729
ABSOLUTE_TOLERANCE = 1e-10
NORMAL = NormalDist()


class OutsideImage(ValueError):
    """The data fail a strict necessary condition for reconstruction."""


class NeedsRadicals(ArithmeticError):
    """This calculation leaves the rational domain of the example code."""


def exact_sqrt(q):
    """Return a nonnegative rational root, or signal the need for a larger field."""
    if q < 0:
        raise ValueError("Negative square")
    root = F(isqrt(q.numerator), isqrt(q.denominator))
    if root*root != q:
        raise NeedsRadicals(f"Square root of {q} is irrational")
    return root


@dataclass(frozen=True)
class Cosine:
    sign: int
    square: F

    def __post_init__(self):
        if (type(self.sign) is not int or self.sign not in (-1, 0, 1)
                or type(self.square) not in (int, F) or not 0 <= self.square < 1
                or (self.sign == 0) != (self.square == 0)):
            raise OutsideImage("Need a signed cosine of magnitude below one")

    def scaled(self, square):
        return self.sign * exact_sqrt(self.square * square)


@dataclass(frozen=True)
class Readings:
    """Three groups in equation (7.1). Indices in Python start at zero."""
    first: tuple
    within: tuple   # column j has j entries, for i < j
    across: tuple   # column j has j + 1 entries, for i <= j

    def __post_init__(self):
        g = len(self.first)
        if (not g or len(self.within) != g or len(self.across) != g
                or any(len(self.within[j]) != j or len(self.across[j]) != j+1 for j in range(g))):
            raise ValueError("Expected one diagonal and two triangular lists")

    def count(self):
        return len(self.first) + sum(map(len, self.within)) + sum(map(len, self.across))


def collect(g, single, meet):
    return Readings(tuple(single(i) for i in range(g)),
                    tuple(tuple(meet(i, j) for i in range(j)) for j in range(g)),
                    tuple(tuple(meet(i, g+j) for i in range(j+1)) for j in range(g)))


def exact_readings(G):
    def score(i, j):
        t = G[i][j]
        return Cosine((t > 0) - (t < 0), F(t*t, G[i][i]*G[j][j]))

    return collect(len(G)//2, lambda i: F(G[i][i]), score)


def apply(A, x):
    return [dot(row, x) for row in A]


def add(A, B):
    return [[a + b for a, b in zip(s, t, strict=True)] for s, t in zip(A, B, strict=True)]


def assemble(A, S, inv):
    """Equation (3.1). inv is the inverse of A."""
    B = mul(A, S)
    C = add(inv, mul(S, B))
    return [a+b for a, b in zip(A, B, strict=True)] + [
        b+c for b, c in zip(transpose(B), C, strict=True)]


def leading_inverses(A):
    """Bordering by one row and column. Positive pivots test A > 0."""
    if not A or any(len(row) != len(A) for row in A) or A != transpose(A):
        raise OutsideImage("A must be nonempty, square and symmetric")
    prev = []
    for j, row in enumerate(A):
        z = apply(prev, row[:j])
        pivot = row[j] - dot(row[:j], z)
        if not pivot > 0:
            raise OutsideImage("A must be positive definite")
        c = 1/pivot if isinstance(pivot, float) else F(1, pivot)
        out = [[v + z[i]*z[k]*c for k, v in enumerate(s)] + [-z[i]*c]
               for i, s in enumerate(prev)]
        out.append([-t*c for t in z] + [c])
        yield out
        prev = out


def decode(A, columns):
    """Use only A and scaled prefixes. Column j is (r/sqrt(q), q), q > 0."""
    g = len(A)
    if len(columns) != g:
        raise ValueError("Wrong number of columns")
    inverses = list(leading_inverses(A))
    S = [[0]*g for _ in range(g)]
    for j in reversed(range(g)):
        v, q = columns[j]
        if len(v) != j+1 or not q > 0:
            raise ValueError("Malformed scaled column")
        P_inv = inverses[j]
        slack = 1 - q*dot(v, apply(P_inv, v))
        if not slack > 0:
            raise OutsideImage(f"Column {j+1} lies on or outside its ellipsoid")
        # The tail is known by symmetry. W has zero principal readings.
        tail = S[j][j+1:]
        Dz = [dot(row[j+1:], tail) for row in A[:j+1]]
        W = [-x for x in apply(P_inv, Dz)] + tail
        tau_sq = (inverses[-1][j][j] + dot(W, apply(A, W))) / slack
        t = tau_sq*q
        # If the prefix vanishes, its factor need not be rational.
        factor = (sqrt(t) if isinstance(t, float) else exact_sqrt(t)) if any(v) else 0
        rhs = [factor*x - y for x, y in zip(v, Dz, strict=True)]
        for i, value in enumerate(apply(P_inv, rhs)):
            S[i][j] = S[j][i] = value
    return assemble(A, S, inverses[-1])


def exact_decode(data):
    """Recover a rational input without supplying its hidden lengths."""
    d = data.first
    if not all(type(x) in (int, F) and x > 0 for x in d):
        raise OutsideImage("Need positive rational diagonal entries")
    g = len(d)
    A = [[F(0)]*g for _ in range(g)]
    columns = []
    for j in range(g):
        A[j][j] = F(d[j])
        for i, c in enumerate(data.within[j]):
            A[j][i] = A[i][j] = c.scaled(d[i]*d[j])
        col = data.across[j]
        # Nonzero prefix entries have a common unknown denominator.
        # Its square cancels when we form ratios to a nonzero entry.
        q = next((d[i]*c.square for i, c in enumerate(col) if c.sign), F(1))
        v = [c.scaled(F(d[i], q)) for i, c in enumerate(col)]
        columns.append((v, q))
    return decode(A, columns)


def raw_readings(G):
    def meet(i, j):
        c = G[i][j] / sqrt(G[i][i]*G[j][j])
        return (pi - acos(c)) / (2*pi)

    return collect(len(G)//2, lambda i: 1 - NORMAL.cdf(1/sqrt(G[i][i])), meet)


def raw_decode(data):
    """Floating-point illustration only. No claim about accuracy near the boundary."""
    g = len(data.first)
    flat = [*data.first, *(v for group in (data.within, data.across) for col in group for v in col)]
    if any(not isfinite(v) or not 0 < v < .5 for v in flat):
        raise OutsideImage("Each probability must lie strictly between zero and one half")
    if any(1 - v in (1, .5) for v in data.first):
        raise ArithmeticError("Positive cut is too near an endpoint for this implementation")
    length = [1/NORMAL.inv_cdf(1 - v) for v in data.first]
    A = [[0.0]*g for _ in range(g)]
    columns = []
    for j in range(g):
        A[j][j] = length[j]**2
        for i, m in enumerate(data.within[j]):
            A[i][j] = A[j][i] = -length[i]*length[j]*cos(2*pi*m)
        columns.append(([-length[i]*cos(2*pi*m) for i, m in enumerate(data.across[j])], 1.0))
    return decode(A, columns)


def angles_only(data):
    """The diagonal is deliberately discarded. The target is normalized."""
    unit = 1 - NORMAL.cdf(1)
    return raw_decode(Readings((unit,)*len(data.first), data.within, data.across))


def sum_meets(G):
    """One extra angle per pair. Neither length is supplied to the decoder."""
    g = len(G)//2
    for i in range(g):
        a, b, c = G[i][i], G[i][i+g], G[i+g][i+g]
        yield (pi-acos((a+b)/sqrt(a*(a+2*b+c))))/(2*pi)


def stretch(G, lengths):
    factors = [*lengths, *(1/x for x in lengths)]
    return [[v*factors[i]*factors[j] for j, v in enumerate(row)] for i, row in enumerate(G)]


def restore(normalized, meets, extra):
    g = len(meets)
    if not g or len(extra) != g or any(not 0 < t < .5 for t in extra):
        raise OutsideImage("Missing or invalid bearings of sums")
    lengths = []
    for i, m in enumerate(extra):
        theta, alpha = pi*(1-2*meets[i][i]), pi*(1-2*m)
        if not 0 < alpha < theta:
            raise OutsideImage("The sum must lie strictly between its two directions")
        ratio = sin(alpha)/sin(theta-alpha)
        lengths.append(sqrt(sqrt(normalized[g+i][g+i])/ratio))
    return stretch(normalized, lengths)


def example(g, k, *, exact):
    """Generate T first, form TᵀT by dot products, then hide T from the inverse."""
    if g < 1 or k < 0:
        raise ValueError("Invalid example size or index")
    rng = Random(SEED + 100*g + k)
    number = F if exact else lambda a, b: a/b
    R = [[0]*g for _ in range(g)]
    S = [[0]*g for _ in range(g)]
    for i in range(g):
        R[i][i] = number(rng.randint(3, 5), 4)
        for j in range(i, g):
            if i != j:
                R[i][j] = number(rng.randint(-2, 2), 2*g+1)
            if k:
                S[i][j] = S[j][i] = number(rng.randint(-4, 4), g+3)
    # The lower right block of T is R⁻ᵀ. Solve RᵀD = I by substitution.
    D = identity(g)
    for i in range(g):
        for j in range(i+1):
            D[i][j] = (D[i][j] - sum(R[t][i]*D[t][j] for t in range(i))) / R[i][i]
    T = [r + z for r, z in zip(R, mul(R, S), strict=True)] + [[0]*g + row for row in D]
    return mul(transpose(T), T)


def check_symplectic(G):
    """Test the form identity on all columns using the same sign convention as the PDF."""
    if not G or len(G) % 2 or any(len(row) != len(G) for row in G) or G != transpose(G):
        raise AssertionError("Expected a symmetric matrix of even order")
    g = len(G)//2
    for i, u in enumerate(G):
        for j, v in enumerate(G):
            if dot(u[:g], v[g:]) - dot(u[g:], v[:g]) != int(j == i+g)-int(i == j+g):
                raise AssertionError(f"Symplectic identity failed at ({i}, {j})")


def distance(A, B):
    largest = 0
    for r, s in zip(A, B, strict=True):
        for x, y in zip(r, s, strict=True):
            gap = abs(x - y)
            if not isfinite(gap):
                raise ArithmeticError("Non-finite error in matrix comparison")
            largest = max(largest, gap)
    return largest


def rational_run():
    total = 0
    for g in range(1, 10):
        for k in range(10):
            G = example(g, k, exact=True)
            check_symplectic(G)
            data = exact_readings(G)
            recovered = exact_decode(data)
            if data.count() != g*(g+1) or recovered != G or exact_readings(recovered) != data:
                raise AssertionError(f"Rational round trip failed for g={g}, case {k}")
            total += 1
    return total


def numerical_run():
    maxima = [0.0]*3
    for g in range(1, 41):
        G = example(g, 11, exact=False)
        data = raw_readings(G)
        normalized = angles_only(data)
        target = stretch(G, [1/sqrt(G[i][i]) for i in range(g)])
        full = restore(normalized, data.across, tuple(sum_meets(G)))
        errors = [distance(raw_decode(data), G), distance(normalized, target), distance(full, G)]
        if (data.count() != g*(g+1)
                or not all(isfinite(e) and e < ABSOLUTE_TOLERANCE for e in errors)):
            raise AssertionError(f"Numerical round trip failed for g={g}, errors {errors}")
        maxima = [max(current, new) for current, new in zip(maxima, errors, strict=True)]
        print(f"g={g:2d}  {errors[0]:.4e}  {errors[1]:.4e}  {errors[2]:.4e}")
    return maxima


if __name__ == "__main__":
    n = rational_run()
    print("        mixed       normalized  with sums")
    maxima = numerical_run()
    print(f"Exactly recovered {n} rational matrices across g = 1 to 9")
    print("Maximum absolute errors across g = 1 to 40", *(f"{e:.5g}" for e in maxima))
