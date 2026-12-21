"""Exact tables driving the experiments, in the units specified by each header."""
import argparse
import csv
from decimal import Decimal
from fractions import Fraction as F
from io import StringIO
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificates import ROOT, MICRO, certify, inputs

VIZ = ROOT / "visualizations"


def walks():
    yield ["s", "u", "x1", "x2", "sum_x", "y1", "y2", "x1_y2", "once", "twice", "partner_dot"]
    for size in (2, 1):
        for s in (1, -1):
            for u in (size, -size):
                # In this slice B = S. The cross term in C is s + u.
                first = 2+s*s
                second = 2+u*u
                gram = ((1, 0, s, 1), (0, 1, 1, u),
                        (s, 1, first, s+u), (1, u, s+u, second))
                def energy(k):
                    v = (1, 1, 1, k)
                    return sum(v[i]*gram[i][j]*v[j] for i in range(4) for j in range(4))
                yield [s, u, 1, 1, 2, first, second, 1+2+second, energy(1), energy(2), s+u]


def ties():
    yield ["p", "t", "twice_left", "twice_right", "energy"]
    for p in range(-2, 3):
        for t in range(-2, 3):
            center = F(-p, t) if t else F(0)
            left, right = center-1, center+1
            x = (p+t*left)**2 + t*t
            y = (p+t*right)**2 + t*t
            assert x == y and all(z.denominator == 1 for z in (2*left, 2*right, x))
            yield [p, t, 2*left, 2*right, x]


def disks():
    yield ["p5", "q5", "remaining"]
    for m in range(-4, 5):
        for n in range(-4, 5):
            yield [m, n, 25 - m*m - n*n]


def budgets():
    yield ["g", "energy", "mixed", "original", "sums", "fixed_lower", "fixed_upper"]
    for g in range(1, 9):
        d = g*(g+1)
        yield [g, d+1, d, g**2, d, d+1, d+1 if g <= 4 else d+g]


def units():
    yield ["g", "integer", "unit"]
    for g, V in sorted(inputs().items()):
        *_, raw, scaled = certify(g, V)
        yield [g] + [f"{Decimal(a+c)/MICRO:.6f}" for a, _, c in (raw, scaled)]


def tables():
    return dict(four=list(walks()), ties=list(ties()), disk=list(disks()),
                budgets=list(budgets()), units=list(units()))


def csv_bytes(rows):
    buf = StringIO()
    csv.writer(buf, lineterminator="\n").writerows(rows)
    return buf.getvalue().encode()


def streams():
    actual = tables()
    obj = {}
    for name, rows in actual.items():
        yield VIZ / (name + ".csv"), csv_bytes(rows)
        obj[name] = [dict(zip(rows[0], [str(x) if isinstance(x, str) else int(x) for x in row],
                              strict=True)) for row in rows[1:]]
    yield VIZ / "tables.js", ("const tables = " + json.dumps(obj, separators=(",", ":")) + ";\n").encode()


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true", help="replace the five CSV files and their JS copy")
    write = args.parse_args().write
    for path, expected in streams():
        if write:
            path.write_bytes(expected)
        elif path.read_bytes() != expected:
            raise SystemExit(f"Different values in {path.name}")
        print(path.name, len(expected), "bytes")
