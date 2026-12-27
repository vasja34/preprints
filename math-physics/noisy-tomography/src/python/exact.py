"""Exact controls for the fixed lists, arbitrary positive trials and the critical triple.

All matrices are rows. Unit directions divide the outer products by squared length.
The integer labels do not need square roots in either normalization.
"""
import csv
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def check(ok, note):
    if not ok:
        raise ValueError(note)


def labels(g):
    with (DATA / "labels.tsv").open() as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t") if int(r["g"]) == g]
    vectors = [list(map(int, r["coordinates"].split())) for r in rows]
    check(g in range(1, 5) and len(vectors) == g * (g + 1) + 1, "unknown or incomplete list")
    check(all(len(v) == 2*g and any(v) for v in vectors), "invalid label")
    check([int(r["index"]) for r in rows] == list(range(1, len(rows)+1)), "label order")
    return vectors


def dot(a, b):
    return sum(u*v for u, v in zip(a, b, strict=True))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def product(a, b):
    cols = list(zip(*b, strict=True))
    return [[dot(u, v) for v in cols] for u in a]


def shifted(a, t):
    return [[v+t if i == j else v for j, v in enumerate(row)] for i, row in enumerate(a)]


def inverse(a):
    n = len(a)
    check(n > 0 and all(len(v) == n for v in a), "square input required")
    u = [list(map(Q, r)) + e for r, e in zip(a, eye(n))]
    for j in range(n):
        p = next((i for i in range(j, n) if u[i][j]), None)
        check(p is not None, "singular matrix")
        u[p], u[j] = u[j], u[p]
        u[j] = [v/u[j][j] for v in u[j]]
        for i in range(n):
            if i != j and u[i][j]:
                u[i] = [x-u[i][j]*y for x, y in zip(u[i], u[j])]
    out = [v[n:] for v in u]
    check(product(a, out) == eye(n), "inverse check")
    return out


def symmetric(a):
    return bool(a) and all(len(v) == len(a) for v in a) and a == list(map(list, zip(*a)))


def pivots(a):
    """Unpivoted symmetric elimination. Terminate at a zero, even on the last row."""
    check(symmetric(a), "symmetric matrix required")
    u = [list(map(Q, v)) for v in a]
    for i, r in enumerate(u):
        p = r[i]
        yield p
        if not p:
            return
        for j in range(i+1, len(u)):
            scale = r[j]/p  # the evolving upper triangle stores both factors
            for k in range(j, len(u)):
                u[j][k] -= scale*r[k]


def positive(a):
    return all(p > 0 for p in pivots(a))


def design(g, unit):
    vectors = labels(g)
    weights = [dot(v,v) if unit else 1 for v in vectors]
    return vectors, weights


@lru_cache(maxsize=None)
def floor_matrix(g, unit):
    """One positive and g(g+1) negative squares, certified by a congruence."""
    v, w = design(g, unit)
    def omega(a, b):
        return dot(a[:g], b[g:])-dot(a[g:], b[:g])
    m = [[Q(omega(a,b)**2, p*q) for b,q in zip(v,w)] for a,p in zip(v,w)]
    t = eye(len(m))
    t[0][1] = t[1][0] = 1
    t[1][1] = -1
    ds = list(pivots(product(product(t, m), t)))
    check(len(ds) == len(m) and ds[0] > 0 and all(s < 0 for s in ds[1:]), "inertia")
    return inverse(m)


def bracket(g, unit, bits=36):
    """lo <= gamma < hi. Upper bound is strictly supercritical."""
    check(isinstance(bits, int) and bits > 0, "positive integer precision")
    h = floor_matrix(g, unit)
    def exceeds(x):
        return positive(shifted(h, x))
    high = Q(1)
    while not exceeds(high):
        high *= 2
    while exceeds(high / 2):
        high /= 2
    low = high/2
    for _ in range(bits):
        mid = (low+high)/2
        if exceeds(mid):
            high = mid
        else:
            low = mid
    return low, high


@lru_cache(maxsize=None)
def admitted(g, unit, lam):
    check(lam > 0, "positive penalty required")
    h = floor_matrix(g, unit)
    # The diagonal formula for the raw triple proves equality exactly.
    check((g == 1 and not unit and lam == 1) or positive(shifted(h, lam)),
          "penalty is not certified, use a strict upper endpoint")


def read(v, w, x):
    return [dot(a, [dot(row, a) for row in x])/p for a,p in zip(v,w, strict=True)]


def turn(x):
    n = len(x)
    g = n//2
    return [[x[(i+g)%n][(j+g)%n] * (1 if (i < g) == (j < g) else -1)
             for j in range(n)] for i in range(n)]


def force(v, w, lam, y, x):
    r = turn(x)
    for a,p,e,b in zip(v, w, read(v,w,x), y, strict=True):
        c = lam*(e-b)/p
        for i,u in enumerate(a):
            for j,t in enumerate(a):
                r[i][j] += c*u*t
    return r


def error_sq(g, unit, lam, y, trial):
    """Exact upper bound on squared Frobenius error for an SPD rational trial."""
    lam, y = Q(lam), list(map(Q,y))
    admitted(g, unit, lam)
    v, w = design(g, unit)
    n = 2*g
    x = [list(map(Q,row)) for row in trial]
    check(len(y) == len(v) and len(x) == n and positive(x), "shape or positive definiteness")
    c = sum(Q(dot(a,a),p)**2 for a,p in zip(v,w))
    radius = (2*n+lam*dot(y,y))*(n+lam*c)
    tr = sum(x[i][i] for i in range(n))
    res = sum((a-b)**2 for r,s in zip(force(v,w,lam,y,x),inverse(x))
              for a,b in zip(r,s))
    return radius*tr**2*res


def shortcut(y):
    a,b,c = map(Q,y)
    if c <= max(a,b):
        return None
    p,q = 1/(c-a),1/(c-b)
    return (p,Q(0),q) if p+q == c else None


def trial_at(y, t):
    """Return (x11,x12,x22) of the inverse pencil. None means failed positivity."""
    p,q,r = map(Q,y)
    a,b,c = 2*t-p-r,2*t-q-r,t-r
    det = a*b-c*c
    if a <= 0 or det <= 0:
        return None
    return b/det,-c/det,a/det


def bisection(y, steps, history=None):
    """The upper endpoint is included, the lower excluded."""
    check(isinstance(steps,int) and steps >= 0, "nonnegative step count required")
    y = tuple(map(Q, y))
    u = 1 + max(Q(0), *y)
    lo,hi = Q(0),u
    for _ in range(steps):
        t = (lo+hi)/2
        x = trial_at(y,t)
        keep_left = x is not None and sum(x) <= t
        if history is not None:
            history.append((t, x, keep_left))
        if keep_left:
            hi = t
        else:
            lo = t
    x = trial_at(y,hi)
    check(x is not None and sum(x) <= hi and hi-lo == u/2**steps, "broken bracket")
    return lo,hi,x,8*u**4/2**steps


def matrix(x):
    a,c,b = x
    return [[a,c],[c,b]]
