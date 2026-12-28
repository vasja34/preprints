"""Exact examples for the channel and the two dimension tables.

Run without arguments for the finite checks. All dimensions are in symbols.
In prefix mode the four residuals can be given as fractions, e.g. 3/2.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, log
import os
from pathlib import Path
import subprocess
import sys


def bits(mask):
    return mask.bit_count()


def subsets(n):
    for k in range(n + 1):
        for c in combinations(range(n), k):
            yield sum(1 << i for i in c)


def labels(mask):
    return tuple(i + 1 for i in range(mask.bit_length()) if mask >> i & 1)


EDGE_TABLE = tuple([0, 3, 5, 6, 6][bits(s)] for s in range(16))


def validate(v, n):
    """Test single increments and all adjacent pairs of increments."""
    if len(v) != 1 << n or v[0] != 0:
        raise ValueError("Expected a normalized subset table")
    for s in range(1 << n):
        for i in range(n):
            si = s | (1 << i)
            if v[si] < v[s]:
                raise ValueError(f"Decreasing table at {labels(s)}, label {i+1}")
            for j in range(i):
                sj = s | (1 << j)
                if v[si] + v[sj] < v[s] + v[si | sj]:
                    raise ValueError(f"Submodularity fails at {labels(s)}, labels {i+1},{j+1}")


def constraints(v, residual):
    return [(s, v[s] - sum(residual[i - 1] for i in labels(s)))
            for s in subsets(len(residual))]


def greedy(v, budget, residual):
    """Return the chosen steps, positive intervals, spent budget and fractions."""
    n = len(residual)
    if not n or n > 12:
        raise ValueError("The exact subset checker accepts 1 to 12 labels")
    v = tuple(map(F, v))
    p = tuple(map(F, residual))
    validate(v, n)
    d = tuple(v[1 << i] for i in range(n))
    if any(not (x > 0 and 0 <= y <= x) for x, y in zip(d, p)):
        raise ValueError("Residuals must lie between zero and the positive answer sizes")
    for mask, need in constraints(v, p):
        if need > budget:
            raise ValueError(f"Subset {labels(mask)} requires {need}, budget {budget}")
    steps, intervals = [], []
    t, s = F(0), 0
    while True:
        c = [v[s | (1 << i)] - v[s] for i in range(n)]
        time, j = min(((p[i] / c[i], i) for i in range(n) if c[i]),
                      default=(F(2), None))
        assert time >= t
        stop = min(time, F(1))
        if t < stop:
            # The end of the interval is where p_i / t is smallest.
            assert all(stop * c[i] <= p[i] for i in range(n))
            intervals.append((s, stop - t))
        if time > 1:
            break
        steps.append((j + 1, c[j], time))
        t, s = time, s | (1 << j)
    cost = sum(v[T] * mass for T, mass in intervals)
    assert cost == v[s] - sum(p[i - 1] for i in labels(s)) <= budget
    assert sum(mass for _, mass in intervals) == 1 and len(intervals) <= n + 1
    shares = tuple(1 - sum((v[T | (1 << i)] - v[T]) * mass for T, mass in intervals) / d[i]
                   for i in range(n))
    for i, share in enumerate(shares):
        x = p[i] / d[i]
        assert 0 <= share <= 1
        # Uniform finite-n loss, checked without extracting a root.
        assert 1 - x - share <= F(n - 1, n) ** n
        if n > 1 and x:
            left = 1 - (1 - x - share) / (x * (n - 1))
            assert left >= 0 and left ** (n - 1) >= x
        else:
            assert share >= 1 - x
    return steps, intervals, cost, shares


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def blocks(n, h):
    """Compressed example. Return D, d, rA, rB and the nonempty block types."""
    if not (4 <= n <= 256 and 2 <= h <= n - 2):
        raise ValueError("This calculator uses 4 <= n <= 256 and 2 <= h <= n-2")
    D, d = comb(n, h), comb(n - 1, h - 1)
    types = [(j, choose(n - j - 1, h - 2), choose(n - j - 1, h - j + 1))
             for j in range(3, n)]
    types = [row for row in types if row[1] or row[2]]
    assert sum(j * (x + y) for j, x, y in types) == D
    assert sum(x + (j - 1) * y for j, x, y in types) == d
    r_b = sum(F(x + (j - 1) ** 2 * y, j * d) for j, x, y in types)
    return D, d, F(h, n), r_b, types


def profile(n, h, k, types):
    """Both computations are exact, first in coordinates then by block."""
    if not 1 <= k <= n:
        raise ValueError("Use a nonempty subset of the list")
    j_a = comb(n, h) - choose(n - k, h)
    g_a = choose(n - k, h - k)
    j_b = sum(min(k, j) * x + (j - (k == 1)) * y for j, x, y in types)
    g_b = sum((k == 1) * x + max(0, j - k) * y for j, x, y in types)
    assert (j_a, g_a) == (j_b, g_b)
    return j_a, g_a


def best_common(n, h, fraction):
    """Send a last block randomly to achieve an exact common fraction on B.

    Return the fraction affordable on A with the same budget and this cost.
    """
    b = F(fraction)
    if not 0 <= b <= 1:
        raise ValueError("Use a fraction between zero and one")
    D, d, _, _, types = blocks(n, h)
    offers = [(F(e, j), j * count) for j, x, y in types
              for e, count in [(1, x), (j - 1, y)] if count]
    bill, remaining = F(0), d * b
    for rate, size in sorted(offers, reverse=True):
        bought = min(remaining / rate, F(size))
        remaining -= rate * bought
        bill += bought
    assert remaining == 0
    return bill / D, bill


def span(rows):
    space = {0}
    for v in rows:
        space |= {w ^ v for w in space}
    return frozenset(space)


def dim(U):
    d = len(U).bit_length() - 1
    assert 2**d == len(U)
    return d


def rref_spaces(d):
    """Enumerate binary row spaces once, with distinct reduced echelon forms."""
    for k in range(d + 1):
        for pivots in combinations(range(d), k):
            free = [(i, j) for i, p in enumerate(pivots) for j in range(p + 1, d)
                    if j not in pivots]
            for values in product((0, 1), repeat=len(free)):
                rows = [1 << p for p in pivots]
                for (i, j), value in zip(free, values):
                    rows[i] |= value << j
                yield span(rows)


def small_lists():
    edges = list(combinations(range(4), 2))
    A = [span(1 << j for j, edge in enumerate(edges) if i in edge) for i in range(4)]
    B = [span([v] + [w << 3 for w in range(1, 8) if bits(w & v) % 2 == 0])
         for v in (1, 2, 4, 7)]
    return A, B


def triple_basis(triple):
    """Three shared generators followed by a private generator for each label."""
    rows = [next(iter((U & V) - {0})) for U, V in combinations(triple, 2)]
    for U in triple:
        rows.append(min(U - span(rows)))
    assert dim(span(rows)) == 6
    for i, U in enumerate(triple):
        assert span(v for v in rows if v in U) == U
    return tuple(tuple(j for j, v in enumerate(rows) if v in U) for U in triple)


@lru_cache(maxsize=1)
def spaces():
    A, B = small_lists()
    for s in list(subsets(4))[1:]:
        def pair(arr):
            selected = [arr[i - 1] for i in labels(s)]
            return dim(span(set.union(*(set(U) for U in selected)))), dim(frozenset.intersection(*selected))
        assert pair(A) == pair(B) == (EDGE_TABLE[s], [0, 3, 1, 0, 0][bits(s)])
        if bits(s) == 3:
            assert triple_basis([A[i - 1] for i in labels(s)]) == triple_basis([B[i - 1] for i in labels(s)])
    candidates = list(rref_spaces(6))
    assert len(set(candidates)) == len(candidates) == 2825
    result = []
    for arr in (A, B):
        best = [0] * 7
        for U in candidates:
            best[dim(U)] = max(best[dim(U)], sum(dim(U & A_i) for A_i in arr))
        hull = []
        for j, y in enumerate(best):
            while len(hull) > 1:
                (i0, y0), (i1, y1) = hull[-2:]
                if (y1 - y0) * (j - i1) > (y - y1) * (i1 - i0):
                    break
                hull.pop()
            hull.append((j, y))
        energy = sum(F((v - u) ** 2, 48 * (j - i))
                     for (i, u), (j, v) in zip(hull, hull[1:]))
        result.append((best, hull, energy))
    assert [r[2] for r in result] == [F(1, 2), F(5, 9)]
    return result


def integer(x):
    assert x.denominator == 1
    return int(x)


def cross_rows():
    for index, p in enumerate(product(range(7), repeat=4)):
        residual = tuple(F(t, 2) for t in p)
        minimum = max(need for _, need in constraints(EDGE_TABLE, residual))
        _, _, cost, shares = greedy(EDGE_TABLE, minimum, residual)
        yield ("P", index, integer(minimum * 2), integer(cost * 12), *(integer(x * 36) for x in shares))
    for n in range(4, 13):
        for h in range(2, n - 1):
            D, d, _, r_b, types = blocks(n, h)
            for k in range(1, n + 1):
                yield ("B", n, h, k, comb(n, k), D, d, *profile(n, h, k, types),
                       integer(27720 * d * r_b))
    for name, (best, _, _) in zip("AB", spaces()):
        yield ("S", name, 2825, *best)


def show(args):
    if args[0] == "prefix" and len(args) == 6:
        steps, paths, cost, shares = greedy(EDGE_TABLE, F(args[1]), tuple(map(F, args[2:])))
        for i, gain, time in steps:
            print(f"label {i}, new symbols {gain}, entry time {time}")
        for s, mass in paths:
            print(f"send {labels(s)} with probability {mass}")
        print("cost", cost, "fractions", *shares)
    elif args[0] == "blocks" and len(args) in (3, 4):
        n, h = map(int, args[1:3])
        D, d, r_a, r_b, types = blocks(n, h)
        for row in types:
            print("j=%d lines=%d hyperplanes=%d" % row)
        print(f"word={D} answer={d} rA={r_a} rB={r_b} ratio={r_b/r_a}")
        if len(args) > 3:
            share, bill = best_common(n, h, args[3])
            print("A fraction", share, "bill", bill)
    elif args == ["spaces"]:
        for name, (best, hull, energy) in zip("AB", spaces()):
            print(name, "2825 subspaces, dimension totals", *best)
            print("exposed points", hull, "reciprocal exponent", energy)
    else:
        raise ValueError("Choose prefix budget p1 p2 p3 p4 | blocks n h [fraction] | spaces")


def controls():
    for n in (4, 8, 16, 32, 64, 128, 256):
        h = int(log(n)) + 1
        *_, types = blocks(n, h)
        for k in range(1, n + 1):
            profile(n, h, k, types)
        for t in range(13):
            gap, _ = best_common(n, h, F(t, 12))
            x = 1 - t / 12
            # Illustrative limit comparison, separate from the rational checks.
            assert float(gap) + 1e-13 >= (1 - x + x * log(x) if x else 1)
    rows = [",".join(map(str, row)) for row in cross_rows()]
    print(f"{len(rows)} labelled records. Profiles, prefix costs and subspace maxima checked.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        binary = Path(target) / "release" / "dimension-tables-controls"
        rust = subprocess.check_output([binary], text=True).splitlines()
        assert len(rows) == len(rust)
        for line, (expected, actual) in enumerate(zip(rows, rust), 1):
            assert actual == expected, (line, actual, expected)
        print("The independent Rust computations agree on every record.")
    else:
        print("Use the verification script to include the independent Rust computation.")


if __name__ == "__main__":
    try:
        if len(sys.argv) == 1:
            controls()
        else:
            show(sys.argv[1:])
    except (ValueError, ZeroDivisionError) as exc:
        sys.exit(f"Rejected. {exc}")
