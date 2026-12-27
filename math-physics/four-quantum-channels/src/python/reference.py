#!/usr/bin/env python3
"""Independent finite checks. Only the final TSV records cross the language boundary."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import erfc, log, sqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
SLOTS = [(0, 2), (1, 3), (2, 3), (0, 1), (0, 3), (1, 2)]
NAMES = "IDMUTABF"


def require(value, message):
    if not value:
        raise ValueError(message)


def bases(q, d):
    """Compute the coefficient by the action of each map on the input unit."""
    a, b, i, j = q
    diagonal_input = i == j
    return (int((a, b) == (i, j)), int(diagonal_input and (a, b) == (i, j)),
            int(diagonal_input and a == b), int(diagonal_input), int((a, b) == (j, i)),
            int(diagonal_input and a == i), int(diagonal_input and b == i),
            int(d == 2 and (a, b) in ((i, j), (1 - i, 1 - j))))


def psd(rows):
    """Rational Schur complements. A zero pivot requires an entirely zero row."""
    if not all(row == list(column) for row, column in zip(rows, zip(*rows))):
        return False
    mat = [[F(x) for x in row] for row in rows]
    while mat:
        pivot, *top = mat.pop(0)
        if pivot < 0 or (pivot == 0 and any(top)):
            return False
        if pivot:
            mat = [[b - row[0] * a / pivot for a, b in zip(top, row[1:])] for row in mat]
        else:
            mat = [row[1:] for row in mat]
    return True


def orbit(q):
    # The position of a letter's first occurrence canonically names its class.
    return tuple(q.index(w) for w in q)


def constraints(patterns, k):
    # Two products of support indicators agree when the common refinements coincide.
    # Repeated factors in a product need only be tested once.
    classes = {}
    for inds in combinations_with_replacement(range(len(patterns)), k):
        rows = tuple(zip(*(patterns[n] for n in inds)))
        bits = sum(1 << n for n in set(inds))
        classes.setdefault(orbit(rows), set()).add(bits)
    return [(min(row), other) for row in classes.values() for other in sorted(row)[1:]]


def classify(d, k, key):
    digits = range(d)
    quads = list(product(digits, repeat=4))
    pats = sorted({orbit(q) for q in quads})
    lookup = {q: 1 << pats.index(orbit(q)) for q in quads}
    rules = constraints(pats, k)
    sums = [[lookup[a, a, i, j] for a in digits] for i, j in product(digits, repeat=2)]
    neg = set(bit for n, row in enumerate(sums) if n % (d + 1) for bit in row)
    forbidden = sum(neg)
    diagonal = sums[::d + 1]
    eligible = 0
    result = {}
    for mask in range(1 << len(pats)):
        if mask & forbidden:
            continue
        sizes = {sum(bool(mask & bit) for bit in row) for row in diagonal}
        if 0 in sizes or len(sizes) != 1:
            continue
        eligible += 1
        if not all((mask & a == a) == (mask & b == b) for a, b in rules):
            continue
        t = {q: int(bool(mask & bit)) for q, bit in lookup.items()}
        names = [name for n, name in enumerate(NAMES)
                 if all(bases(q, d)[n] == value for q, value in t.items())]
        require(len(names) == 1, f"Unknown table {d} {t}")
        choi = [[t[a, b, i, j] for j, b in product(digits, repeat=2)]
                for i, a in product(digits, repeat=2)]
        herm = all(t[a, b, 0, 0] == t[b, a, 0, 0] for a, b in product(digits, repeat=2))
        cp = psd(choi)
        # For these candidates, positive by Choi or transposition. Otherwise a
        # non-Hermitian output on E00 witnesses failure. Never use this as a general test.
        pos = cp or names == ["T"]
        require(herm == pos, "Positivity status unresolved")
        bits = "".join(map(str, t.values()))
        result[key + "." + names[0]] = f"{sizes.pop()}:{int(herm)}{int(pos)}{int(cp)}:{bits}"
    result[key] = f"{1 << len(pats)} {eligible} {len(result)}"
    expected = set(NAMES if key == "square" else NAMES[:-1])
    require({s[-1] for s in result if "." in s} == expected, f"Unexpected list for {key}")
    return result


def joint_answer(m, s, t):
    """Analytic tail for display only. The tests use exact integer lengths."""
    h = log(m) - (m - s) * log(m - s) / m if m > s else log(m)
    return h, erfc(t / sqrt(2 * h)) / 2


def sufficient_pairs(m):
    # Work backwards from pairs of orbits on which some formula differs.
    data = {}
    for q in product(range(m), repeat=4):
        code = sum(1 << n for n, (u, v) in enumerate(SLOTS) if m == 2 or q[u] == q[v])
        data.setdefault(code, set()).add(bases(q, m)[:4])
    if any(len(v) != 1 for v in data.values()):
        return []
    necessary = {x ^ y for x, y in combinations(data, 2) if data[x] != data[y]}
    return [s for s in range(64) if all(s & difference for difference in necessary)]


def coverage_profile():
    """Binary case. Resolve all sparse, real trace-zero basis directions by observation."""
    positions = list(product(range(2), repeat=4))
    vectors = []
    for i, j in product(range(2), repeat=2):
        vectors.append({(0, 1, i, j): 1, (1, 0, j, i): 1})
    for i, j in combinations_with_replacement(range(2), 2):
        vectors.append({(a, a, u, v): 1 - 2 * a for a in range(2) for u, v in [(i, j), (j, i)]})
    require(all(sum(q in v for v in vectors) == 1 for q in positions), "Dependent directions")
    masks = []
    for v in vectors:
        masks.append(sum(1 << positions.index(q) for q in v))
        require(all(sum(v.get((a, a, i, j), 0) for a in range(2)) == 0
                    for i, j in product(range(2), repeat=2)), "Changed trace")
        # Turn this direction into a concrete nonmember with Choi matrix I/2 + v/4.
        candidate = {q: F(bases(q, 2)[2], 2) + F(v.get(q, 0), 4) for q in positions}
        indices = list(product(range(2), repeat=2))
        require(psd([[candidate[a, b, i, j] for j, b in indices] for i, a in indices]),
                "Infeasible binary alternative")
        require(any(t.denominator == 4 for t in candidate.values()), "Still in the list")
    counts = Counter(q.bit_count() for q in range(1 << 16) if all(q & m for m in masks))
    require(min(counts) == 7 and counts[7] == 256 and sum(counts.values()) == 10935, "Coverage")
    return [counts[i] for i in range(17)]


def cube_edge():
    def backward(x):
        return x[1:] + x[:1]

    def rotate(x):
        return x[-1:] + x[:-1]

    def tick(x, by):
        return f"{(int(x, 2) + by) % 8:03b}"

    return [int(backward(tick(rotate(tick(f"{i:03b}", -2)), 1)), 2) for i in range(8)]


def joined(row):
    return ",".join(map(str, row))


def report():
    data = classify(2, 2, "square")
    for d, k in [(2, 3), (3, 2), (4, 2)]:
        data.update(classify(d, k, f"tick{d}"))
        data[f"addresses{d}"] = str((d ** 4 - d) // 2)
    for m in (2, 3, 8, 9):
        data[f"pairs{m}"] = joined(sufficient_pairs(m))
    data["edge"] = joined(cube_edge())
    data["coverage"] = joined(coverage_profile())
    return "".join(f"{key}\t{value}\n" for key, value in sorted(data.items()))


def rust(target):
    env = dict(os.environ, CARGO_TARGET_DIR=str(target))
    return subprocess.check_output(["cargo", "run", "--release", "--locked", "--offline", "--quiet"],
                                   env=env, cwd=ROOT / "src/rust", text=True)


def compare(actual, expected):
    if actual != expected:
        rows = set(actual.splitlines()) ^ set(expected.splitlines())
        raise ValueError("Native and reference results differ in " + repr(sorted(rows)[:4]))


def main():
    if len(sys.argv) > 1:
        raise SystemExit("Run python3 -IB src/python/reference.py with no arguments.")
    output = Path(os.environ["SHTUKA_RUN"]) if "SHTUKA_RUN" in os.environ else None
    expected = report()
    with TemporaryDirectory() as tmp:
        actual = rust(Path(os.environ.get("CARGO_TARGET_DIR", tmp)))
    if output is not None:
        (output / "native.tsv").write_text(actual)
        (output / "reference.tsv").write_text(expected)
    compare(actual, expected)
    print(expected, end="")
    for m in (3, 8, 9):
        for s in (1, 2):
            h, value = joint_answer(m, s, 1)
            print(f"{m} words, {s} singled out, H = {h:.10f}, rank at t = 1 approximately {value:.10f}")
    print("Exact lists agree for d = 2, 3, 4. Binary square includes the fair flip.")
    print(f"Compared {len(expected.splitlines())} records, including all binary address masks.")


if __name__ == "__main__":
    main()
