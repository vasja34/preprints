"""Exact certificates for the first eleven grids. The native control sorts actual times."""
from fractions import Fraction
from math import cos, gcd, isclose, isqrt, pi, sin, sqrt
from pathlib import Path
import csv
import subprocess
import sys


def sign(a, b):
    """Sign of a + b sqrt(2), comparing squares only on opposing signs."""
    if not a or not b or (a < 0) == (b < 0):
        return (a + b > 0) - (a + b < 0)
    return (1 if a > 0 else -1) * (1 if a*a > 2*b*b else -1)


def difference(x, y):
    return x[0]-y[0], x[1]-y[1]


def pairs():
    p = q = 1
    for _ in range(11):
        yield p, q
        p, q = p + 2*q, p + q


def choose(n, eps):
    if type(n) is not int or n < 1 or not 0 <= eps <= Fraction(1, 2):
        raise ValueError("budget or tolerance outside domain")
    p = q = 1
    while 3*(p+q)-2 <= n and (p+q)**2*eps <= 1:
        p, q = p + 2*q, p + q
    return p, q


def exact(p, q):
    if q < 1 or p < 1 or abs(p*p-2*q*q) != 1 or gcd(p, q) != 1:
        raise ValueError("positive Pell pair required")
    floors = [isqrt(2*j*j) for j in range(q)]
    order = sorted(range(q), key=lambda j: j*p % q)
    times = [(-floors[j], j) for j in order] + [(1, 0)]
    top = (0, 0)
    for x, y in zip(times, times[1:]):
        gap = difference(y, x)
        if sign(*gap) <= 0 or sign(3-2*q*gap[0], -2*q*gap[1]) < 0:
            raise ArithmeticError("ordering or gap bound failed")
        if sign(*difference(gap, top)) > 0:
            top = gap
    return p, q, q+floors[-1], 3*q-2, *top


def trace(q):
    """Pairs (a,b) denote a+b sqrt(2). Tags U and L denote the two arms."""
    yield 0, 0, "U"
    for j in range(q-1):
        old = isqrt(2*j*j)
        new = isqrt(2*(j+1)**2)
        yield -old, j, "L"
        for m in range(new-old):
            yield m-new, j+1, "U"


def verify():
    rows = [exact(p, q) for p, q in pairs()]
    with (Path(__file__).with_name("grids.csv")).open() as f:
        reader = csv.reader(f)
        assert next(reader) == "p q tests cap a b".split()
        assert rows == [tuple(map(int, r)) for r in reader]
    for p, q, tests, cap, a, b in rows:
        queries = list(trace(q))
        assert tests == len(queries) <= cap
        for x, y, arm in queries:
            assert sign(x, y) >= 0
            assert sign(1-x-(arm == "U"), 1-y-(arm == "L")) >= 0
        assert sign(3-2*q*a, -2*q*b) >= 0
        amplitude = 1/(4*pi*q)
        assert 2*amplitude*abs(sin(pi*q*sqrt(2))) <= 1/(2*q*q)
    assert rows[2] == (7, 5, 10, 13, -4, 3)
    assert rows[-1][:4] == (8119, 5741, 13858, 17221)
    assert choose(13, Fraction(1, 100)) == (7, 5)
    assert choose(13, Fraction(1, 16)) == (3, 2)
    for e, expected in [(Fraction(1,100), Fraction(11,20)),
                        (Fraction(1,50), Fraction(7,10)),
                        (Fraction(1,16), Fraction(11,8))]:
        _, q = choose(13, e)
        assert 3*q*e+Fraction(2,q) == expected
    for v in (0, .3, .6, .8, .9, .99):
        for r in (.5, 1, 2, sqrt(2)):
            t = 2*r/sqrt(1-v*v)
            assert isclose(t*t, (v*t)**2+(2*r)**2, rel_tol=2e-13)
            assert isclose(sqrt(t*t-(v*t)**2), 2*r, abs_tol=2e-12)
    beta = sqrt(2)-1
    for amp in (beta/(4*pi), .04):
        def clock(t):
            return t + amp*cos(2*pi*(t-(t>1)-.5)/beta)
        for i in range(101):
            for h in (1, sqrt(2)):
                assert abs(clock(i/100+h)-clock(i/100)-h) < 2e-13
        assert abs(clock(.5)-clock(0)-.5) > .02
        assert abs(clock(2.1)-clock(1.1)-1) > .01
    return rows


if __name__ == "__main__":
    results = verify()
    for row in results:
        print(*row)
    if len(sys.argv) > 1:
        actual = subprocess.check_output([sys.argv[1]], text=True)
        if results != [tuple(map(int, row.split())) for row in actual.splitlines()]:
            raise SystemExit("Independent grids disagree")
        print("Rust and Python agree on all six integers in each of eleven rows.")
    print("Verified legal endpoints, cutoffs, ripple amplitudes, flight times and restricted starts.")
