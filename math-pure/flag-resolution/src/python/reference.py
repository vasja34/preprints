"""Exact finite checks for One Grid Forces Unbounded Dimension.

Only the Python standard library is needed. The Rust comparison uses raw
integers throughout. No floating point equality is part of that protocol.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import factorial
from pathlib import Path
import subprocess


def flat(cuts, q, one=1):
    """F[q] on one to three cuts in units with total mass one."""
    if not 1 <= len(cuts) <= 3:
        raise ValueError("Choose one to three distinct labels.")
    if any(a+b >= 0 for a, b in combinations(cuts, 2)):
        return 0
    rank = sum(map(q, cuts)) - (len(cuts)-1)*one
    return rank + (q(-sum(cuts)) if len(cuts) == 3 else 0)


def ladder(u):
    """Grid exercise. The first three nonnegative singles are 1/2, 1/4, u."""
    if type(u) not in (F, int) or not 0 <= u <= F(1, 8):
        raise ValueError("Give an exact fraction in [0, 1/8].")
    return 2*u, 1-8*u, 6*u


def plan(n):
    """Successive summands of the binary addition plan for the event d >= 2n."""
    if type(n) is not int or n < 1:
        raise ValueError("Use a positive integer.")
    a = 1
    pairs = []
    for bit in bin(n)[3:]:
        pairs.append((a, a))
        a *= 2
        if bit == "1":
            pairs.append((1, a))
            a += 1
    return pairs


def row(tag, *items):
    return " ".join(map(str, (tag, *items))) + "\n"


def compact_grid():
    """Use all ordered tuples, including each boundary and a zero mixture weight."""
    drops = (7, 4, 2, 1, 1, 0)

    def q(i):
        return sum(drops[i:]) if i >= 0 else 30-q(-i)

    for length in (1, 2, 3):
        for cuts in product(range(-6, 7), repeat=length):
            yield row("grid", length, *cuts, flat(cuts, q, 30))


# A, B, C in that order. A code 2 omits the label.
WINDOW = [(2, 0), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1), (6, 1)]
QUERIES = list(product((-1, 0, 1, 2), repeat=3))[:-1]


def window(rank_id, cuts):
    """The integer dimension from the regular formula and a single exception."""
    d, shift = WINDOW[rank_id]
    loss = sum(d//2 + x*shift for x in cuts if x != 2)
    changed = 3 <= rank_id <= 5 and cuts[rank_id-3] == 0 and cuts.count(-1) == 2
    return max(0, d-loss) + int(changed)


def all_rows():
    for p in (2, 3, 5):
        for i in range(7):
            for cuts in QUERIES:
                yield row("field", p, i, *cuts, window(i, cuts))


def weights(drops, v):
    x, y, z = drops
    if not x > y > z > 0 or x+y+z > F(1, 2):
        raise ValueError("Use positive strictly decreasing masses of sum at most 1/2.")
    if not max(0, y+z-x, 2*z-y) <= v <= z:
        raise ValueError("Parameter outside the efficient segment.")
    return (1-2*(x+y+z), 2*(x-y-z+v), 4*(y-2*z+v), *([4*(z-v)]*3), 6*v)


def excess(m, cuts, steps=4):
    """Return the excess in count units times steps**3.

    Radius one. Each cut x is stored as steps*m*x. Partition the phase
    interval only at the cuts in the cell. Integrate each box by its volume.
    """
    if type(m) is not int or type(steps) is not int or m < 1 or steps < 1:
        raise ValueError("Use positive integers for cell count and subdivision.")
    if len(cuts) != 3 or any(type(x) is not int for x in cuts):
        raise ValueError("Need three integer cut numerators.")
    cells = {}
    constant = -m
    target = -m*steps
    for x in cuts:
        target -= min(m*steps, max(-m*steps, x))
        j, f = divmod(abs(x), steps)
        sign = 1 if x <= 0 else -1
        constant += sign*min(m, j)
        if f and j < m:
            cells.setdefault(j, []).append((f, sign))

    def boxes(entries):
        knots = sorted({0, steps, *(f for f, _ in entries)})
        return [(b-a, sum(s for f, s in entries if b <= f))
                for a, b in zip(knots, knots[1:])]

    value = 0
    for box in product(*(boxes(entries) for entries in cells.values())):
        volume = steps**(3-len(cells))
        count = constant
        for width, delta in box:
            volume *= width
            count += delta
        value += volume*max(count, 0)
    return value - max(target, 0)*steps**2


def phases():
    seen = set()
    for m in (3, 6):
        r = 4*(m+1)
        nonzero = sharp = total = 0
        for cuts in combinations_with_replacement(range(-r, r+1), 3):
            gap = excess(m, cuts)
            ceiling = max(0, 8-abs(4*m+sum(cuts)))**2
            assert 0 <= 2*gap <= ceiling
            if gap:
                assert cuts not in seen
                seen.add(cuts)
                nonzero += 1
                sharp += int(2*gap == ceiling)
            singles = [min(8*m, max(0, 4*m-x)) for x in cuts]
            pairs = [max(0, a+b-8*m) for a, b in combinations(singles, 2)]
            target = max(0, sum(singles)-16*m)
            yield row("phase", m, *cuts, *(16*z for z in singles+pairs), 16*target+gap)
            total += 1
        print(f"m={m}  triples={total}  positive={nonzero}  positive equalities={sharp}")


def primitive(n, x):
    """Polynomial P_n of the directed Gaussian comparisons."""
    return sum((-1)**k * x**(2*k+1) / (2**k * factorial(k) * (2*k+1))
               for k in range(n+1))


def checks():
    left, right = F(628489, 10**6), F(628490, 10**6)
    assert 2*primitive(12, left) < primitive(13, 3*left)
    assert primitive(12, 3*right) < 2*primitive(13, right)
    assert 2*primitive(6, 3*left)+primitive(6, left) < 3*primitive(7, 2*left)
    assert primitive(10, F(2)) < F(11963, 10000)
    assert primitive(17, F(3)) > F(124988, 100000)
    assert ladder(F(1, 12)) == (F(1, 6), F(1, 3), F(1, 2))
    assert ladder(F(1, 16)) == (F(1, 8), F(1, 2), F(3, 8))
    assert plan(3) == [(1, 1), (1, 2)]
    # Without 3 | m the three indicators can be identical. At these
    # cuts y = 0 and the excess is 2/3, above the 1/2 envelope.
    assert excess(1, (-1, -1, -1), 3) == 18


def compare(executable, expected):
    data = subprocess.run([executable], check=True, stdout=subprocess.PIPE).stdout
    if data != expected:
        a, b = data.splitlines(), expected.splitlines()
        n = next((j for j, pair in enumerate(zip(a, b)) if pair[0] != pair[1]),
                 min(len(a), len(b)))
        raise ValueError(f"Native output first differs at row {n+1}: {a[n:n+1]} vs {b[n:n+1]}")
    print("Native rows agree byte for byte.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="directory containing the Rust executable")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use Python with assertions enabled.")
    checks()
    data = "".join(line for block in (compact_grid(), all_rows(), phases())
                   for line in block).encode("ascii")
    assert data.count(b"\n") == 2379+1323+39054
    print("rows", data.count(b"\n"), "sha256", sha256(data).hexdigest())
    if args.compare:
        compare(args.compare.resolve() / "flag-resolution-controls", data)


if __name__ == "__main__":
    main()
