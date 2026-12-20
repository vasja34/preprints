"""Compute the two readings of Theorem 10.1 at one prime, as CSV."""
import argparse
import csv
from io import StringIO
from math import isqrt
import sys


def valuation(p, a):
    if p < 2:
        raise ValueError("Expected a prime")
    if a == 0:
        raise ValueError("The scalar must be nonzero")
    n = 0
    while a % p == 0:
        a //= p
        n += 1
    return n


def readings(v, depth):
    k = min(v, depth)
    return k, v + k


def compare(p, tests, depths=None):
    if p < 2 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        raise ValueError("The place must be prime")
    probes = [(a, valuation(p, a)) for a in tests]
    b = max([1] + [v for _, v in probes])
    h, k = depths or (b, b + 1)
    if min(h, k) < 1 or h == k:
        raise ValueError("Use two distinct positive depths")
    for a, v in probes:
        yield ("given", p, a, v, h, *readings(v, h), k, *readings(v, k))
    n = min(h, k) + 1
    yield ("first_separating_power", p, p**n, n, h, *readings(n, h), k, *readings(n, k))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=3, help="a small prime (default 3)")
    parser.add_argument("--depths", type=int, nargs=2, metavar=("H", "K"),
                        help="omit to choose two successive depths at or above the tested range")
    parser.add_argument("probes", type=int, nargs="*", help="nonzero integer multipliers")
    args = parser.parse_args()
    output = StringIO()
    table = csv.writer(output, lineterminator="\n")
    table.writerow("role p multiplier valuation h kernel_h width_h k kernel_k width_k".split())
    try:
        # 2**(4*d) already exceeds any d-digit decimal. Avoid constructing a
        # huge power when even the smallest admissible base will not fit.
        limit = sys.get_int_max_str_digits()
        if limit and args.depths and min(args.depths) >= 4 * limit:
            raise ValueError("The separating power exceeds the decimal output limit")
        table.writerows(compare(args.prime, args.probes, args.depths))
    except ValueError as error:
        parser.error(str(error))
    sys.stdout.write(output.getvalue())
