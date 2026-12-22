"""Exact examples for the four observers. None of the finite routines decides an infinite join."""
from __future__ import annotations

import argparse
import re
from fractions import Fraction
from math import gcd, isqrt
from typing import Iterable

BIT_LIMIT = 12000


def ceiling_power(c: Fraction, n: int) -> int:
    if n < 1 or not 0 < c < 1:
        raise ValueError("choose a positive width and a cut strictly between zero and one")
    return -(-(c.denominator**n) // (c.numerator**n))


def row_gap(r: Fraction, width: int, blocks: int) -> Fraction:
    if not 0 <= r <= 1 or width < 1 or blocks < 0:
        raise ValueError("rank, width or multiplicity out of range")
    if r.denominator.bit_length()*width*blocks > BIT_LIMIT:
        raise ValueError("exact grid exceeds the display budget")
    return (1-r**width)**blocks


def stage(cut: Fraction, k: int, strict: bool) -> tuple[int, int]:
    """This function knows the requested question, without a rank or a system."""
    if not 1 <= k <= 4:
        raise ValueError("this example displays stages one through four")
    return k*k + (k if strict else 0), ceiling_power(cut, k*k)


def forecast(rank: Fraction, cut: Fraction, count: int) -> list[tuple]:
    """Run a numerical control with an explicitly supplied rank."""
    if not 1 <= count <= 4 or not 0 < cut < 1 or not 0 <= rank <= 1:
        raise ValueError("use 0 <= rank <= 1, 0 < cut < 1 and 1 to 4 stages")
    rows = []
    for strict in (False, True):
        missing = Fraction(1)
        leaves = 0
        for k in range(1, count+1):
            n, m = stage(cut, k, strict)
            leaves += n*m
            if leaves*rank.denominator.bit_length() > BIT_LIMIT:
                raise ValueError("exact grid exceeds the display budget")
            missing *= row_gap(rank, n, m)
            rows.append((">" if strict else ">=", k, n, m, leaves, m*rank**n, missing))
    return rows


def windows(lo: Fraction, hi: Fraction, count: int) -> list[tuple]:
    """First passing common width after the previous choice. Stop on a resource limit."""
    if not 0 <= lo < hi <= 1 or not 1 <= count <= 6:
        raise ValueError("need 0 <= low < high <= 1 and 1 to 6 rows")
    rows = []
    n = 0
    for k in range(count):
        eps = Fraction(1, 4*2**k)
        while True:
            n += 1
            m = ceiling_power((lo+hi)/2, n)
            low, high = 1-row_gap(lo,n,m), 1-row_gap(hi,n,m)
            if low <= eps and 1-high <= eps:
                rows.append((k,eps,n,m,low,1-high))
                break
    return rows


def validate_prime(p: int) -> None:
    if not 2 <= p <= 97 or any(p % d == 0 for d in range(2,isqrt(p)+1)):
        raise ValueError("use a prime from 2 through 97")


def valuation(p: int, z: int) -> int:
    validate_prime(p)
    if not 0 < abs(z) <= 10**6:
        raise ValueError("each multiplier must be nonzero with magnitude at most 1000000")
    e = 0
    while z % p == 0:
        z //= p
        e += 1
    return e


def menu(p: int, values: Iterable[int]) -> tuple[int, int, list[tuple]]:
    validate_prime(p)
    entries = list(values)
    if len(entries) > 16:
        raise ValueError("use at most 16 multipliers")
    b = max((valuation(p, x) for x in entries), default=0)
    low, high = p**(b+1), p**(b+2)
    queried = [(z, valuation(p,z)) for z in entries] + [(low,b+1),(high,b+2)]
    return b, high, [(z,v,gcd(z,low),gcd(z,high)) for z,v in queried]


def directed(a: int, b: int, n: int) -> list[tuple]:
    if not (0 <= a <= 100 and 0 <= b <= 100 and 0 <= n <= 100):
        raise ValueError("use nonnegative depths through 100")
    answer = max(0,min(n,b)-a)
    rows = []
    for t in range(n+1):
        xt, yt = max(0,t-a), max(0,t-b)
        diff = max(0,xt-yt)
        rows.append((t,xt,yt,diff,answer-diff,abs(t-min(b,n))))
    return rows


def columns(start: int, limit: int) -> list[tuple]:
    """Costs against every two-column test below the chosen upper bound."""
    if not 0 <= start <= 20 or not 0 <= limit <= 20:
        raise ValueError("display up to 20 base levels and 20 test levels")
    rows = []
    for a in range(limit+1):
        for b in range(limit+1):
            x = Fraction(max(0,start+1-a)+max(0,start+1-b),2)
            y = Fraction(max(0,start+2-a)+max(0,start-b),2)
            rows.append((a,b,x,y,max(0,x-y),max(0,y-x)))
    return rows


def escape(last: int) -> list[tuple]:
    """Each row gives bounds on the infinite limit. The finite word is only a witness."""
    if not 1 <= last <= 100:
        raise ValueError("display between 1 and 100 patches")
    return [(j,Fraction(1,j*2**j),Fraction(1,2**j),1-Fraction(1,2**j),
             Fraction(1,(j+1)*2**(j+1)),Fraction(1,2**j)) for j in range(1,last+1)]


def fraction(value: str) -> Fraction:
    if not re.fullmatch(r"[+-]?[0-9]{1,6}(?:/[0-9]{1,6})?",value):
        raise argparse.ArgumentTypeError("use an integer or fraction such as 1/2")
    try:
        q = Fraction(value)
    except (ZeroDivisionError, ValueError) as exc:
        raise argparse.ArgumentTypeError("use a fraction such as 1/2") from exc
    if q.denominator>100 or abs(q.numerator)>100:
        raise argparse.ArgumentTypeError("use a reduced numerator and denominator through 100")
    return q


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(required=True,dest="which")
    for name, fields in [("cut", ("rank","cut")), ("window", ("low","high"))]:
        sub = cmd.add_parser(name)
        for f in fields:
            sub.add_argument(f,type=fraction)
        sub.add_argument("rows",type=int)
    sub = cmd.add_parser("menu")
    sub.add_argument("prime",type=int)
    sub.add_argument("multipliers",type=int,nargs="*")
    sub = cmd.add_parser("length")
    for f in ("a","b","n"):
        sub.add_argument(f,type=int)
    sub = cmd.add_parser("columns")
    sub.add_argument("base",type=int)
    sub.add_argument("ceiling",type=int)
    cmd.add_parser("escape").add_argument("last",type=int)
    a = parser.parse_args()
    try:
        if a.which == "cut":
            rows = forecast(a.rank,a.cut,a.rows)
            print("Numerical control with supplied rank. The finite rows alone do not decide coverage.")
            print("rule stage width count copies load missing")
        elif a.which == "window":
            rows = windows(a.low,a.high,a.rows)
            print("k tolerance width count low_response high_gap")
        elif a.which == "menu":
            cap,first,rows = menu(a.prime,a.multipliers)
            print(f"cap {cap} | depths {cap+1} and {cap+2} | first distinguishing power {first}")
            print("multiplier valuation lower_gcd upper_gcd")
        elif a.which == "columns":
            rows = columns(a.base,a.ceiling)
            print("a b cost_X cost_Y X_over_Y Y_over_X")
        elif a.which == "escape":
            rows = escape(a.last)
            print("j rank reservation cumulative lower_beyond_j upper_beyond_j")
        else:
            rows = directed(a.a,a.b,a.n)
            print("test X_to_test Y_to_test lower_bound error distance")
        for row in rows:
            print(*row)
        if a.which=="columns":
            print("maxima",max(t[-2] for t in rows),max(t[-1] for t in rows))
        if a.which=="cut":
            print(f"Series criterion with given rank | at least {a.rank>=a.cut} | strict {a.rank>a.cut}")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
