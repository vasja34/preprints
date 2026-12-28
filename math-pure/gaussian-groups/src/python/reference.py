"""Certified finite examples and exact checks for Gaussian groups.

Only rational interval endpoints enter the certificate. The decimal display
rounds each endpoint outwards. The optional native controls use log densities.
"""
from dataclasses import dataclass
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from math import comb, isqrt
from pathlib import Path
import os
import subprocess
import sys

SCALE = 10 ** 50


def floor(x):
    return x.numerator // x.denominator


def down(x):
    return F(floor(x * SCALE), SCALE)


def up(x):
    return -down(-x)


def as_interval(x):
    return x if isinstance(x, Interval) else Interval(F(x), F(x))


def decimal(x, direction):
    with localcontext() as ctx:
        ctx.prec = 14
        ctx.rounding = direction
        return str(Decimal(x.numerator) / Decimal(x.denominator))


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        if self.lo > self.hi:
            raise ArithmeticError("Reversed bounds")

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, x):
        y = as_interval(x)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        y = as_interval(x)
        ends = [a * b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, x):
        y = as_interval(x)
        if y.lo <= 0:
            raise ValueError("A certified denominator must be positive")
        return self * Interval(1 / y.hi, 1 / y.lo)

    def __rtruediv__(self, x):
        return as_interval(x) / self

    def __str__(self):
        return "[" + decimal(self.lo, ROUND_FLOOR) + ", " + decimal(self.hi, ROUND_CEILING) + "]"


def sqrt_i(x):
    """Integer floor of SCALE times the square root, plus one unit above."""
    x = as_interval(x)
    return Interval(F(isqrt(floor(x.lo * SCALE**2)), SCALE),
                    F(isqrt(floor(x.hi * SCALE**2)) + 1, SCALE))


def atan_inverse(n):
    """Two successive partial sums for arctan(1/n)."""
    start = sum(F((-1)**j, (2*j+1) * n**(2*j+1)) for j in range(40))
    return Interval(start, start + F(1, 81 * n**81))


PI = 16 * atan_inverse(5) - 4 * atan_inverse(239)
NORMALIZER = sqrt_i(2 * PI)


@lru_cache(maxsize=512)
def exp_pos(t):
    """Enclose exp(t) for nonnegative t by summing at argument at most one."""
    if not 0 <= t <= 8192:
        raise ValueError("The density calculator accepts arguments from 0 to 128")
    steps = 0
    while t > 1:
        t /= 2
        steps += 1
    low, high = down(t), up(t)
    s, term = as_interval(1), as_interval(1)
    for j in range(1, 42):
        term = term * Interval(low, high) / j
        term = Interval(down(term.lo), up(term.hi))
        s += term
    # The first omitted term is at most term_41 / 42. Later ratios are smaller.
    out = Interval(s.lo, up(s.hi + 2 * term.hi / 42))
    for _ in range(steps):
        out = Interval(down(out.lo ** 2), up(out.hi ** 2))
    return out


def density(n, x):
    x = as_interval(x)
    if x.lo <= 0:
        raise ValueError("Use a strictly positive density argument")
    denom = Interval(exp_pos(x.lo*x.lo / 2).lo, exp_pos(x.hi*x.hi / 2).hi)
    return n / (NORMALIZER * denom)


def certify(ell, h, a, u, w, d):
    """Equations for the union loss and low-block count. Inputs are exact."""
    if not (2 <= ell <= 1024 and 3 <= h <= 2**ell):
        raise ValueError("Use 2 <= ell <= 1024 and 3 <= h <= 2^ell")
    a, u, w, d = (F(x) for x in (a, u, w, d))
    if not 0 < a < 1 or min(u, w, d) <= 0:
        raise ValueError("Use 0 < a < 1 and positive u,w,d")
    n = 2 ** ell
    theta = sqrt_i(1 - F(1, h))
    sigma = sqrt_i(1-a*a)
    rho = sqrt_i(1-a*a*(1-F(1, h)))
    beta, v = (u-rho*w)/(a*theta), (u-a*d)/sigma
    K = beta*rho/(a*theta)-w
    if min(K.lo, v.lo, beta.lo) <= 0:
        raise ValueError("Uncertified input. K, v and beta must be positive")
    Uu, Uw, Ub = [density(n,x)/x for x in (u,w,beta)]
    Lv, Ld = (density(n,x)*x/(1+x*x) for x in (v,d))
    extra = density(n,w)*Ub/K
    loss, prob = Uu+Uw+extra, 4/Lv+2/Ld
    return dict(beta=beta, K=K, v=v, Uu=Uu, Uw=Uw, Ub=Ub, Lv=Lv, Ld=Ld,
                extra=extra, F=loss, P=prob)


def decision(values):
    return "SEPARATED" if values["F"].hi + values["P"].hi < 1 else "INCONCLUSIVE"


def failures(n, p):
    """The extremal count, including the fair-light exercise."""
    p = F(p)
    if not 2 <= n <= 10000 or not 0 < p < 1:
        raise ValueError("Use 2 to 10000 lights and 0 < p < 1")
    mu = n*p
    t = 1+(n-1)*p
    k = floor(t)
    mass = {k: mu*(k+1-t)/k, k+1: mu*(t-k)/(k+1)}
    mass[0] = 1-sum(mass.values())
    assert min(mass.values()) >= 0
    assert sum(j*x for j,x in mass.items()) == mu
    assert sum(j*j*x for j,x in mass.items()) == mu*t
    return mass


def counts(n, h, p):
    """Return the two generating polynomials as coefficients in powers of s."""
    p = F(p)
    if not 2 <= h <= n <= 64 or not 0 <= p <= F(1,n-h+1):
        raise ValueError("The two certified laws require 2 <= h <= n <= 64 and 0 <= p <= 1/(n-h+1)")
    def expand(low):
        mass = [F(0)] * (n+1)
        for j in range(h + (not low)):
            coeff = comb(n,j)*(p**j - (p**h if low else 0))
            for i in range(j+1):
                mass[i] += (-1)**(j-i)*comb(j,i)*coeff
        if low:
            mass[n] += p**h
        assert min(mass) >= 0 and sum(mass) == 1
        for j in range(h+1):
            assert sum(comb(i,j)*v for i,v in enumerate(mass)) == comb(n,j)*p**j
        return mass
    return expand(False), expand(True)


def diameter(n, h, p):
    """The attainable diameter for the Bernoulli range in Appendix A."""
    p = F(p)
    first, second = counts(n, h, p)
    event = tuple(range(h % 2, h + 1, 2))
    gap = sum(first[j]-second[j] for j in event)
    total = sum(abs(u-v) for u, v in zip(first, second)) / 2
    bound = F(0) if h == n else comb(n,h)*p**h*sum(
        comb(h,j)*F(n-h,n-j) for j in event)
    assert gap == total == bound
    return event, total


def cube():
    """Compare all 256 sign patterns, including the two constant signs."""
    from collections import Counter
    before = Counter()
    for a, b in product(range(8), range(2)):
        mask = sum(1 << i for i in range(8) if ((a & i).bit_count()+b) % 2)
        before[mask] += 1
    weights = Counter()
    for mask, multiplicity in before.items():
        weights[mask.bit_count()] += multiplicity
    rows = [(F(before[mask],16), F(weights[mask.bit_count()], 16*comb(8,mask.bit_count())))
            for mask in range(256)]
    for indices in combinations(range(8), 3):
        for pattern in product(range(2), repeat=3):
            positions = [m for m in range(256)
                         if tuple(m >> i & 1 for i in indices) == pattern]
            for j in (0,1):
                assert sum(rows[m][j] for m in positions) == F(1,8)
    assert sum(abs(x-y) for x, y in rows)/2 == F(7,10)
    return rows


def tree(h, n):
    """Exact squared bounds for n lines in general position in dimension h."""
    if not 2 <= h <= n:
        raise ValueError("Use 2 <= h <= n and a field admitting the prescribed list")
    j = min(n-h,h//2)
    lower = F(2*j, (h+j)**2)
    D = F(n-h, n)
    upper = 2*D*min(D, F(1, h//2+1))
    assert lower <= upper
    if n <= h+1:
        assert lower == upper
    return j, lower, upper


# Enumerate every binary tree with small integer leaf multiplicities.
# A nonnegative flag of integer heights is a tuple of its positive cuts.
FULL = frozenset(range(8))
ZERO = frozenset([0])
LINES = tuple(frozenset([0,i]) for i in (1,2,4,7))


def span(points):
    result = {0}
    for v in points:
        result |= {v ^ u for u in result}
    return frozenset(result)


def dim(space):
    return len(space).bit_length()-1


@lru_cache(maxsize=None)
def add_flags(A, B):
    L, R = (FULL,)+A, (FULL,)+B
    cuts = []
    for level in range(1, len(L)+len(R)-1):
        terms = (v for i in range(max(0,level-len(R)+1),min(level+1,len(L)))
                 for v in L[i] & R[level-i])
        piece = span(terms)
        if piece == ZERO:
            break
        cuts.append(piece)
    assert sum(map(dim, cuts)) == sum(map(dim, A+B))
    return tuple(cuts)


def pairing(A, B):
    return sum(dim(x & y) for x in A for y in B)


@lru_cache(maxsize=None)
def roots(m):
    if sum(m) == 1:
        return frozenset([(LINES[m.index(1)],)])
    flags = set()
    for u in product(*(range(x+1) for x in m)):
        v = tuple(x-y for x,y in zip(m,u))
        if not sum(u) or u > v:
            continue
        for A in roots(u):
            for B in roots(v):
                flags.add(add_flags(A,B))
    return frozenset(flags)


def all_orders(limit=8):
    count = pairs = 0
    maximum = F(0)
    for m in product(range(limit+1),repeat=4):
        M = sum(m)
        if not 1 <= M <= limit:
            continue
        flags = roots(m)
        assert flags
        count += 1
        D = min(m)
        for A,B in combinations(flags,2):
            pairs += 1
            squared = pairing(A,A)+pairing(B,B)-2*pairing(A,B)
            assert squared <= 2*D*min(D,F(M,2))
            maximum = max(maximum,F(squared,M*M))
    return count,pairs,maximum


CASES = [(256,3,"0.4","24",w,"18.2") for w in ("18.9","18.95","19","19.1","19.2")]
CASES += [(256,h,"0.4","24",w,"18.2") for h in (4,5,6) for w in ("18.5","18.75","19")]
CASES += [(128,3,"0.35","16.2","12.8","12.5"), (64,6,"0.3","12.6","9.5","9.25")]


def reference_rows():
    for n in range(2, 25):
        for s in range(1,8):
            mass = failures(n,F(s,8))
            yield ("L",n,s,mass[0].numerator,mass[0].denominator)
    for n in range(3,17):
        for h in range(3,min(n,7)+1):
            for q in (n,2*n):
                a,b = counts(n,h,F(1,q))
                units = [x*q**h for x in a+b]
                assert all(x.denominator == 1 for x in units)
                yield ("P",n,h,q,*(int(x) for x in units))
    for h in range(2,15):
        for n in range(h,33):
            j,lo,hi = tree(h,n)
            yield ("T",h,n,j,lo.numerator,lo.denominator,hi.numerator,hi.denominator)


def controls():
    rows = [",".join(map(str,x)) for x in reference_rows()]
    enclosures = [certify(*args) for args in CASES]
    count, pairs, maximum = all_orders()
    assert maximum == F(1,8)
    print(f"{count} repeated-label inputs. {pairs} root pairs. Maximum squared distance {maximum}.")
    print(f"{len(rows)} exact records and {len(enclosures)} interval certificates.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        binary = Path(target)/"release"/"gaussian-groups-controls"
        native = subprocess.check_output([binary], text=True).splitlines()
        assert len(rows) == len(native)
        for index, (expected,actual) in enumerate(zip(rows,native),1):
            assert expected == actual, (index,expected,actual)
        for args, exact in zip(CASES, enclosures):
            native = subprocess.check_output([binary,*map(str,args)],text=True).split()
            assert len(native) == len(exact)
            for (name,e), raw in zip(exact.items(),native):
                f = F(raw)
                assert 0 < e.lo <= e.hi
                assert e.lo*(1-F(1,10**10)) <= f <= e.hi*(1+F(1,10**10)), (args,name,raw,str(e))
        print("Rust agrees on every exact record. Relative tolerance for the separate log calculation is 1e-10.")
    else:
        print("Use the verification script to include the independent Rust computation.")


def show(args):
    if args[0] == "certify" and len(args)==7:
        values = certify(int(args[1]), int(args[2]), *args[3:])
        for key,value in values.items():
            print(key,value)
        print(decision(values))
    elif args[0] == "tree" and len(args)==3:
        j,lo,hi = tree(int(args[1]),int(args[2]))
        print("two disjoint groups of size",j,"squared bounds",lo,hi)
    elif args[0] == "lights" and len(args)==3:
        for k,v in sorted(failures(int(args[1]),args[2]).items()):
            print(k,v)
    elif args[0] == "counts" and len(args)==4:
        for mass in counts(int(args[1]),int(args[2]),args[3]):
            print(" ".join(f"p({k})={x}" for k,x in enumerate(mass) if x))
        event, total = diameter(int(args[1]), int(args[2]), args[3])
        print("counts in the event", event, "total variation", total)
    elif args == ["cube"]:
        rows = cube()
        print("256 patterns and all 56 triples, total variation", sum(abs(x-y) for x,y in rows)/2)
        for mask in (15, 23):
            print([format(i, "03b") for i in range(8) if mask >> i & 1], *rows[mask])
    else:
        raise ValueError("Choose cube | certify ell h a u w d | counts n h p | tree h n | lights n p")


if __name__ == "__main__":
    try:
        if len(sys.argv)==1:
            controls()
        else:
            show(sys.argv[1:])
    except (ValueError, ZeroDivisionError) as exc:
        sys.exit(f"Rejected. {exc}")
