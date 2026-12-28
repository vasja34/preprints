"""Exact three-sign census and Gaussian comparison. Standard Python only."""

from functools import lru_cache
from itertools import product
from math import log, cos, erf, exp, fsum, pi, sin, sqrt
from pathlib import Path
import os
import subprocess

ROWS = (6, 18, 18, 6)
VALUES = (-3, -1, 1, 3)
DECK = ((0, 3, 3, 0), (5, 0, 12, 1), (1, 12, 0, 5), (0, 3, 3, 0))


def row_choices(total, capacities):
    """Every row once, including zero entries."""
    for i, j, k in product(*(range(min(total, x) + 1) for x in capacities[:3])):
        last = total - i - j - k
        if 0 <= last <= capacities[3]:
            yield (i, j, k, last)


def credit(row):
    return sum(a * b for a, b in zip(row, VALUES))


def distance(i, row):
    return sum(a * abs(VALUES[i] - v) for a, v in zip(row, VALUES))


def measure(table):
    assert len(table) == 4 and all(len(row) == 4 for row in table)
    assert all(a >= 0 for row in table for a in row)
    assert tuple(map(sum, table)) == tuple(map(sum, zip(*table))) == ROWS
    balance = high = loss = 0
    for i, row in enumerate(table):
        balance += credit(row)
        high = max(high, balance)
        loss += distance(i, row)
    return loss, high == 0


def histogram():
    """Choose outside rows, memoize all possible completions of the two middle rows."""
    @lru_cache(maxsize=None)
    def middle(caps):
        result = []
        for one in row_choices(18, caps):
            two = tuple(c - u for c, u in zip(caps, one))
            result.append((credit(one), distance(1, one) + distance(2, two)))
        return result

    hist = [[0] * 145 for _ in range(2)]
    for top in row_choices(6, ROWS):
        left = tuple(x - y for x, y in zip(ROWS, top))
        t = credit(top)
        for bottom in row_choices(6, left):
            rem = tuple(x - y for x, y in zip(left, bottom))
            ok = t <= 0 <= credit(bottom)
            outside = distance(0, top) + distance(3, bottom)
            for change, inside in middle(rem):
                loss = outside + inside
                hist[0][loss] += 1
                if ok and t + change <= 0:
                    hist[1][loss] += 1
    return hist


def wrapped_cost(c):
    """On one period integrate in the original score variable against the wrapped density."""
    if c <= 0:
        raise ValueError("positive length required")
    coeffs = [exp(-0.5 * (pi * j / c) ** 2) for j in range(1, 13)]
    def residual(y):
        return 2*c/pi * fsum(v * sin(pi*j*y/c) / j for j, v in enumerate(coeffs, 1))
    def derivative(y):
        return 1 + 2 * fsum(v * cos(pi*j*y/c) for j, v in enumerate(coeffs, 1))
    n = 512
    def term(i):
        y = (2*i/n-1)*c
        rhs = y + residual(y) + c
        z = rhs
        for _ in range(12):
            z -= (z+residual(z)-rhs)/derivative(z)
        assert abs(z+residual(z)-rhs) < 1e-12
        return (z-c-y)**2 * derivative(y)
    return fsum(term(i) for i in range(n))/n


def median_test(c):
    eps = exp(-pi*pi/(2*c*c))
    q = lambda a: (1-erf(a/sqrt(2)))/2
    mass = .5-2*(q(c)-q(2*c)+q(3*c))
    step = c-4*c*eps/(pi*(1-eps**3))
    return mass, step, 1/sqrt(2*pi)-mass*step



def endpoint(n=640):
    """Use v as the integration coordinate. The u+v factor cancels in the balance."""
    from statistics import NormalDist
    normal = NormalDist()
    cdf = normal.cdf
    inv = normal.inv_cdf

    def equations(t):
        low = inv(1.5 - cdf(t))
        start = sqrt(low*low + 2*log(2))
        width = (10-start)/n
        left = value = 0
        for i in range(n+1):
            v = start+i*width
            u = sqrt(-2*log(exp(-low*low/2)-exp(-v*v/2)))
            a = inv(.5+cdf(v)-cdf(u))
            coeff = 1 if i in (0,n) else (4 if i%2 else 2)
            jac = coeff*exp((a*a-v*v)/2)/u
            left += jac
            value += jac * (u+v) * (2-2*cdf(v))
        return left*width/3, 2*(normal.pdf(0)+normal.pdf(low))-2*value*width/3

    lo, hi = .9, 2.4
    for _ in range(46):
        mid = (lo+hi)/2
        if equations(mid)[0] > .5:
            hi = mid
        else:
            lo = mid
    return mid, equations(mid)[1]

def controls():
    scalar, marked = histogram()
    rows = [f"loss {j} {s} {m}" for j,(s,m) in enumerate(zip(scalar,marked))]
    assert scalar[144] == 49 and marked[112] == 1 and not any(marked[113:])
    assert measure(DECK) == (112, True)
    for perm in (False, True):
        target = tuple(tuple(ROWS[i] if i+j == 3 else 0 for j in range(4))
                       for i in range(4)) if perm else DECK
        for units in range(145):
            held, drift, running, worst = 144-units, 0, 0, 0
            for i, t in enumerate(target):
                moved = tuple(units*x+(held*ROWS[i] if i==j else 0) for j,x in enumerate(t))
                drift += distance(i, moved)
                running += credit(moved)
                worst = max(worst,running)
            rows.append(f"mix {int(perm)} {units} {drift} {worst}")
    for i in (80, 90, 100, 110, 120, 130, 134, 140, 150, 160, 170, 180, 190, 200):
        rows.append(f"step {i} {round(wrapped_cost(i/100)*10**7)}")
    t, dmax = endpoint()
    rows.append(f"ceiling {round(t*1e6)} {round(dmax*1e6)}")
    return rows


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 450
    assert abs(wrapped_cost(1) - .00004192306749) < 1e-13
    assert median_test(1.34)[2] < -.0035
    print("Three signs. Scalar error 1, joint error 7/9. Exactly one joint endpoint table on 48 cards. Marked limiting maximum about 1.385315.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"feedback-loss-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("All 450 records agree, including the census of 1,367,508 integer tables and the Gaussian controls.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
