"""Recover both coefficients from a sparse description of one exact record."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tomography import Inconsistent, NoPair, choose, decode, validate


def sparse(size, terms):
    values = [0]*size
    seen = set()
    for term in terms:
        try:
            index, value = map(int, term.split("="))
        except ValueError:
            raise Inconsistent("Use exponent=coefficient") from None
        if not 0 <= index < size or index in seen:
            raise Inconsistent("Repeated or out-of-range exponent")
        seen.add(index)
        values[index] = value
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, help="prime at least 5")
    parser.add_argument("e", type=int, help="depth at least 2")
    parser.add_argument("a", type=int, help="first known residue")
    parser.add_argument("b", type=int, help="second known residue")
    parser.add_argument("m", help="integer slope or auto for the first repeated slope")
    parser.add_argument("terms", nargs=argparse.REMAINDER, help="exponent=coefficient, omitted entries are zero")
    args = parser.parse_args()
    p, e, a, b = args.p, args.e, args.a, args.b
    try:
        validate(p, e, a, b)
        m = choose(p, a, b) if args.m == "auto" else int(args.m)
        record = sparse((p-1)*p**(e-1), args.terms)
        result, pair, words, heights, rows = decode(p, e, a, b, m, record)
    except NoPair as error:
        parser.exit(3, f"No pair. {error}\n")
    except Inconsistent as error:
        parser.exit(4, f"Inconsistent record. {error}\n")
    except ValueError as error:
        parser.error(str(error))
    print("Slope", m % p**e)
    for mark, word, height in zip(pair, words, heights, strict=True):
        print(f"({mark.x},{mark.y})  base {mark.base}  label {word}  height {height}")
    for depth, (residuals, rhs, digits, _) in enumerate(rows, 2):
        print(f"Depth {depth}  residuals {residuals}  right sides {rhs}  digits {digits}")
    print("Forward comparison passed. Coefficients", result)


if __name__ == "__main__":
    main()
