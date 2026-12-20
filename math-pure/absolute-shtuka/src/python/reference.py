"""Deterministic small-field tables and certified Gaussian readings.

Only the standard library is required. The argument of the tail function
is a signed number of hundredths of a standard deviation. All bounds are
rational, including the enclosure of the normalizing constant.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from fractions import Fraction as F
from functools import cache
from io import StringIO
from pathlib import Path

PAPER = Path(__file__).resolve().parents[2]
SPACE = range(4)
HALF = F(1, 2)


def field(x: int) -> int:
    if type(x) is not int or x not in SPACE:
        raise ValueError("Expected one of the integer codes 0, 1, 2, 3")
    return x


def mul(x: int, y: int) -> int:
    """Multiply in the basis (1, θ) by reducing θ² to θ+1."""
    a, b = field(x) % 2, x // 2
    c, d = field(y) % 2, y // 2
    return (a*c + b*d) % 2 + 2*((a*d + b*c + b*d) % 2)


def line(s: int, a: int, b: int) -> tuple[int, ...]:
    """Evaluate both rows on (1,s). Each image is the span of the value."""
    y = field(a) ^ mul(b, s)
    z = mul(a, a) ^ mul(mul(b, b), s)
    return s, a, b, y, z, int(y != 0), int(z != 0)


def image_rank(columns: tuple[int, ...], k: int) -> int:
    """Enumerate actual images on the reference domain (k,1) and its exceptions."""
    if len(columns) != 4 or k not in range(-3, 4):
        raise ValueError("Expected a two by two matrix and a domain from -3 through 3")
    a, b, c, d = map(field, columns)
    pairs = [(x, y) for x in SPACE for y in SPACE]
    if k == -3:
        pairs = [(0, 0)]
    elif k == -1:
        pairs = [(t, 0) for t in SPACE]
    elif k >= 0:
        pairs = [(mul(t, k), t) for t in SPACE]
    values = {(mul(a, x) ^ mul(b, y), mul(c, x) ^ mul(d, y)) for x, y in pairs}
    return {1: 0, 4: 1, 16: 2}[len(values)]


def extension():
    for code in range(256):
        m = tuple((code // 4**i) % 4 for i in range(4))
        u = tuple(mul(v, v) for v in m)
        for k in range(-3, 4):
            r, t = image_rank(m, k), image_rank(u, k)
            yield code, k, r, t, r+t, int(k <= 1)


def atan_inverse(q: int) -> tuple[F, F]:
    """Alternating partial sums with 20 and 21 terms at 1/q."""
    if q < 2:
        raise ValueError("Expected denominator at least two")
    lo = sum((F((-1)**i, (2*i+1) * q**(2*i+1)) for i in range(20)), F(0))
    return lo, lo + F(1, 41 * q**41)


def sqrt_bounds(lo: F, hi: F) -> tuple[F, F]:
    if not 0 <= lo <= hi:
        raise ValueError("Invalid square root interval")
    scale = 10**24
    return (F(math.isqrt(int(lo * scale**2)), scale),
            F(1 + math.isqrt(int(hi * scale**2)), scale))


@cache
def normalizer() -> tuple[F, F]:
    """Machin's identity gives π = 16 atan(1/5) − 4 atan(1/239)."""
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    return sqrt_bounds(1/(2*(16*b-4*c)), 1/(2*(16*a-4*d)))


@cache
def sigma() -> tuple[F, F]:
    """sqrt(log 2) with a geometric bound on the remainder of 2 atanh(1/3)."""
    lo = sum((F(2, (2*i+1)*3**(2*i+1)) for i in range(24)), F(0))
    return sqrt_bounds(lo, lo + F(2, 49*3**49) * F(9, 8))


def bounds(j: int) -> tuple[F, F]:
    """Enclose P(Z ≥ j/100) using degrees 35 and 36 for exp(-u), u = t²/2."""
    if type(j) is not int or not -300 <= j <= 300:
        raise ValueError("Use integer hundredths between -300 and 300")
    if j < 0:
        a, b = bounds(-j)
        return 1-b, 1-a
    if j == 0:
        return HALF, HALF
    z = F(j, 100)
    term = z
    total = term
    for k in range(1, 37):
        term *= -z*z * F(2*k-1, 2*k*(2*k+1))
        total += term
    low, high = normalizer()
    if total-term <= 0:
        raise ArithmeticError("The lower bound must be positive")
    return HALF - total*high, HALF - (total-term)*low


def rounded(lo: F, hi: F, digits: int = 6) -> int:
    """Report an integer in units of the last place only when rounding is forced."""
    scale = 10**digits
    n = round(lo * scale)
    if lo > hi or not (n-HALF < lo*scale <= hi*scale < n+HALF):
        raise ArithmeticError("This interval does not determine unambiguous rounding")
    return n


def threshold(j: int) -> int:
    if type(j) is not int or not -300 <= j <= 300:
        raise ValueError("Use integer hundredths between -300 and 300")
    lo, hi = sigma()
    z = F(abs(j), 100)
    return (-1 if j < 0 else 1) * rounded(z*lo, z*hi)


def table(header: str, rows: list[tuple[int, ...]]) -> str:
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(header.split())
    writer.writerows(rows)
    return out.getvalue()


def generate() -> dict[str, str]:
    operations = [(a, b, a ^ b, mul(a, b)) for a in SPACE for b in SPACE]
    lines = [line(s, a, b) for s in SPACE for a in SPACE for b in SPACE]
    tails = []
    for j in range(-300, 301):
        lo, hi = bounds(j)
        tails.append((j, rounded(lo, hi), threshold(j), rounded(lo / 2, hi / 2, 7)))
    payload = {"operations": operations, "lines": lines, "tails": tails}
    return {
        "operations.csv": table("a b sum product", operations),
        "lines.csv": table("slope a b value twisted rank twisted_rank", lines),
        "tails.csv": table("hundredths millionths threshold_millionths half_ten_millionths", tails),
        "tables.js": "// Generated by src/python/reference.py. See the CSV files for units.\n"
                     + "window.shtukaData = " + json.dumps(payload, separators=(",", ":")) + ";\n",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="generate into a new directory instead of comparing")
    args = parser.parse_args()
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
    for name, data in generate().items():
        blob = data.encode("utf-8")
        if args.output:
            (args.output / name).write_bytes(blob)
        elif (PAPER / "visualizations" / name).read_bytes() != blob:
            raise SystemExit(f"Different bytes in {name}")
        print(name, len(blob), "bytes")


if __name__ == "__main__":
    main()
