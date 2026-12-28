"""Exact rational controls for two ways of assembling the same marks."""

import os
import subprocess
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path


def dimensions(d):
    if d not in (2, 7):
        raise ValueError("Use the two specified irreducibles.")
    return [tuple(int(i == j) for i in range(d)) for j in range(d)]


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def multiply(a, b):
    d = len(a)
    if d not in (2, 7) or len(b) != d:
        raise ValueError("Mismatched polynomial basis.")
    t = [0]*(2*d-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i+j] += x*y
    # z^d = z - 1 for both d = 2 and d = 7.
    for i in range(len(t)-1, d-1, -1):
        t[i-d+1] += t[i]
        t[i-d] -= t[i]
    return tuple(t[:d])


def operators(d):
    basis = dimensions(d)
    one, z = basis[:2]
    inv = minus(one, basis[-1])
    power = one
    for _ in range(d):
        power = multiply(power, inv)
    div = minus((0,)*d, power)
    assert multiply(inv, z) == one and multiply(div, minus(one, z)) == one
    values = z, minus(one, z), inv, minus(one, div), div, minus(one, inv)
    # Store each multiplication matrix by columns.
    return [tuple(multiply(v, x) for x in basis) for v in values]


def rank(columns):
    """Integer elimination with primitive pivots over Q."""
    basis = {}
    for col in columns:
        v = list(col)
        for at in range(len(v)):
            if not v[at]:
                continue
            if at not in basis:
                g = gcd(*v)
                basis[at] = [x//g for x in v]
                break
            u = basis[at]
            a, b = u[at], v[at]
            v = [a*x-b*y for x, y in zip(v, u, strict=True)]
    return len(basis)


def difference(a, b):
    """Independent tensor axes. Index the input and output by ordered pairs."""
    j, k = len(a), len(b)
    for x, y in product(range(j), range(k)):
        col = [0]*(j*k)
        for i in range(j):
            col[i*k+y] += a[x][i]
        for i in range(k):
            col[x*k+i] -= b[y][i]
        yield col


@cache
def readings(d):
    ops = operators(d)
    return [(i, j, d*d-rank(difference(a, b)),
             d-rank(minus(u, v) for u, v in zip(a, b, strict=True)))
            for i, a in enumerate(ops) for j, b in enumerate(ops)]


@cache
def block(j, k):
    if min(j, k) < 1:
        raise ValueError("Positive lengths required.")
    def shift(m):
        return [[int(i == a+1) for i in range(m)] for a in range(m)]
    return j*k-rank(difference(shift(j), shift(k)))


def distribution(weights):
    if len(weights) != 5 or any(u < 0 for u in weights):
        raise ValueError("Expected five nonnegative multiplicities.")
    pairs = list(enumerate(weights, 1))
    return (sum(i*u for i,u in pairs),
            sum(u*v*block(i,j) for i,u in pairs for j,v in pairs))


def controls():
    rows = []
    for d in (2, 7):
        pair = readings(d)
        for i, j, a, b in pair:
            rows.append(f"pair {d} {i} {j} {a} {b}")
        r = Fraction(sum(v[2] for v in pair), 36*d*d)
        k = Fraction(sum(v[3] for v in pair), 36*d)
        assert r.numerator == k.numerator == 1
        for n in range(1, 11):
            rows.append(f"repeat {d} {n} {(r**(n-1)).denominator} {(k**(n-1)).denominator}")
    for p in product(range(5), repeat=5):
        total, loss = distribution(p)
        rows.append("length " + " ".join(map(str, (*p, total, loss))))
    return rows


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 3217
    assert "repeat 7 3 1764 36" in rows and "repeat 2 3 4 4" in rows
    print("The independent and common-field coincidences are 1/42 and 1/6.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"two-copies-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Rational ranks and finite orbit controls agree on all 3217 records.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
