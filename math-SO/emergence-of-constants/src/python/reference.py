"""Exact cost histograms, unlabelled reconstruction and shared allowances."""
import argparse
import csv
from math import isqrt
from pathlib import Path

FIXTURES = Path(__file__).resolve().parents[2] / "tests" / "fixtures"


def window(t, u, r, collect=True):
    if t not in (0, 1) or min(u, r) < 1:
        raise ValueError("Use trace 0 or 1 and positive u and R")
    limit, delta = r*r, 4*u-t*t
    hist = [0]*(limit+1) if collect else []
    a = w = top = 0
    for y in range(isqrt(4*limit//delta)+1):
        mult = 1 if y == 0 else 2
        v = delta*y*y
        odd = (t*y) % 2
        w += mult*(2*r+1-odd)
        top = max(top, ((2*r-odd)**2+v)//4)
        edge = isqrt(4*limit-v)
        a += mult*(edge + int(edge % 2 == odd))
        if collect:
            for ell in range(odd, edge+1, 2):
                hist[(ell*ell+v)//4] += mult*(2 if ell else 1)
    return a, w, top, hist


def decode(h, r):
    if type(r) is not int or r < 1 or len(h) != r*r+1 or h[0] != 1:
        raise ValueError("Need R squared plus one bins including one zero")
    if any(type(v) is not int or v < 0 for v in h):
        raise ValueError("Use nonnegative integer counts")
    t, u, found = 0, r*r+1, False
    for j in range(1, len(h)):
        extra = h[j] - 2*(isqrt(j)**2 == j)
        if extra:
            if extra not in (2, 4):
                raise ValueError(f"Bad first excess at {j}")
            t, u, found = int(extra == 4), j, True
            break
    a, w, top, check = window(t, u, r)
    for j, (actual, want) in enumerate(zip(h, check)):
        if actual != want:
            raise ValueError(f"Inconsistent bin {j}, expected {want}")
    return a, w, isqrt(top), (4*u-t*t if found else None)


def budget(h, k):
    """Count ordered lists by remaining allowance."""
    if type(k) is not int or k < 0:
        raise ValueError("Invalid list length")
    b = [1]*len(h)
    occupied = [(i, n) for i, n in enumerate(h) if n]
    for _ in range(k):
        b = [sum(n*b[s-i] for i, n in occupied if i <= s) for s in range(len(h))]
    return b[-1]


def power_sum(h, k):
    """Power series via a logarithmic derivative, including the last bin."""
    if not h or h[0] != 1 or k < 0:
        raise ValueError("Require constant coefficient one and nonnegative exponent")
    terms = [(i, n, (k+1)*i) for i, n in enumerate(h) if i and n]
    c = [1]
    for j in range(1, len(h)):
        num = 0
        for i, n, v in terms:
            if i > j:
                break
            num += (v-j)*n*c[j-i]
        q, rem = divmod(num, j)
        if q < 0 or rem:
            raise ArithmeticError("Invalid coefficient")
        c.append(q)
    return sum(c)


def bracket(a, b, k, scale=10**10):
    if min(a, b, k, scale) < 1 or b > a**k:
        raise ValueError("Invalid count or precision")
    bound = (k*scale)**k*b
    left, right = 0, scale*k+1
    while left+1 < right:
        m = (left+right)//2
        if (m*a)**k <= bound:
            left = m
        else:
            right = m
    return left


def report(h, k, r):
    a, w, d, delta = decode(h, r)
    b = power_sum(h, k)
    q = bracket(a, b, k)
    print(f"R={r} k={k} A={a} W={w} D={d} B={b} Delta={delta or 'unresolved'}")
    print(f"D/R={d}/{r} 4A/W={4*a}/{w} {q}/10^10 <= E < {q+1}/10^10")


def opening():
    for r in [22, 107]:
        k = 512
        a = window(0, 1, r, False)[0]
        axis = [1]+[2*(isqrt(j)**2 == j) for j in range(1, r*r+1)]
        b = power_sum(axis, 2*k)
        q = bracket(a, b, k)
        stored = [(x, y, z) for t, u, radius, j, x, y, z in
                  (map(int, row) for row in records("lists.csv"))
                  if (t, u, radius, j) == (0, 1, r, k)]
        if stored != [(a, b, q)]:
            raise ArithmeticError(f"Axis count or endpoint mismatch at R={r}")
        print(f"R={r} A={a} B bits={b.bit_length()} {q} <= 10^10 E < {q+1}")


def records(file):
    with (FIXTURES/file).open() as f:
        data = csv.reader(f)
        next(data)
        yield from data


def reproduce():
    n = m = 0
    for row in records("windows.csv"):
        t, u, r, a, w, w2 = map(int, row[:6])
        ac, wc, top, _ = window(t, u, r, False)
        if (a,w,w2) != (ac,wc,window(t,u,2*r,False)[1]) or row[6] not in ("-",str(top)):
            raise ArithmeticError(f"Window mismatch {row}")
        n += 1
    for row in records("lists.csv"):
        t,u,r,k,a,b,q = map(int,row)
        ac,w,top,h = window(t,u,r)
        bc = power_sum(h,k)
        if (ac,bc,bracket(ac,bc,k)) != (a,b,q) or decode(h,r)[:3] != (ac,w,isqrt(top)):
            raise ArithmeticError(f"List mismatch at {(t,u,r,k)}")
        m += 1
    if (n,m) != (518,110):
        raise ArithmeticError("Fixture missing")
    print(f"Verified {n} windows and {m} integer list counts and brackets")
    opening()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opening",action="store_true")
    parser.add_argument("trial",nargs="*",metavar="R k bins")
    args = parser.parse_args()
    try:
        if args.opening and not args.trial:
            opening()
        elif not args.trial:
            reproduce()
        elif len(args.trial) == 3 and not args.opening:
            r,k = map(int,args.trial[:2])
            if k < 1:
                raise ValueError("Use positive list length")
            report(list(map(int,args.trial[2].split(","))), k, r)
        else:
            parser.error("Use R k comma-separated-bins, or --opening")
    except ValueError as error:
        parser.error(str(error))

