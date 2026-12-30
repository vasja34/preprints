"""Exercise the child-list calculation on changed sheets and bad certificates."""

from itertools import permutations, product
from math import gcd
from pathlib import Path
from string import ascii_letters
import json
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import from_sheet as build

FIVE = "a=ao,b=bo,c=co,o=af,f=bc"
SEVEN = "A=AX,B=BX,C=CY,X=AC,Y=BZ,D=DY,Z=DD"
SQUARE = "A=AX,B=BY,C=CX,D=DY,X=BD,Y=AC"
HEX = "A=FB,B=AC,C=BD,D=CE,E=DF,F=EA"


def ladder(m):
    beam = "D" + "".join(t for t in ascii_letters if t not in "ABCXYD")[:m]
    assert len(beam) == m + 1
    return ",".join(
        ["A=AX", "B=BX", "C=CY", "X=AC", "Y=B" + beam[-1], "D=DY"]
        + [x + "=D" + y for x, y in zip(beam[1:], beam[:-1], strict=True)]
    )


def actions(args):
    return build.run([str(a) for a in args])


def command(*args):
    return subprocess.run(
        [sys.executable, "-IB", "src/python/from_sheet.py", *args],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=10,
    )


def tally(matrix, x):
    assert all(len(row) == len(x) for row in matrix)
    return [sum(row[j] * v for j, v in enumerate(x)) for row in matrix]


def col(matrix, i):
    return [row[i] for row in matrix]


def letters(names, bag):
    return [bag.count(t) for t in names]


def certify(record, rules, e, w):
    """Verify by summing over the original edges, without elimination."""
    names = record["names"]
    pairs = [r[2:] for r in rules.split(",")]
    assert names == "".join(r[0] for r in rules.split(","))
    q, g, m = (record[k] for k in ("q", "g", "m"))
    h, U, V = (record[k] for k in ("h", "U", "V"))
    M, S, k = (record[t] for t in ("M", "signed", "offset"))
    assert m >= 0 and k >= 0 and min(h) > 0 and gcd(*h) == 1
    unit = letters(names, e)
    right = [-x for x in letters(names, w)]
    assert tally(q, right) == [1, 0] and tally(q, unit) == [0, 1]

    def opened(v):
        return [sum(v[j] * pair.count(t) for j, pair in enumerate(pairs)) for t in names]

    assert opened(h) == [2 * x for x in h] and tally(q, h) == [0, 0]
    assert opened(U) == U and tally(q, U) == [1, 0]
    assert opened(V) == V and tally(q, V) == [0, m]
    if "pile" in record:
        assert min(record["pile"]) > 0 and tally(q, record["pile"]) == record["cell"]
    if k:
        assert any(val <= h[i] for i, row in enumerate(M) for val in row)
    assert min(map(min, M)) > 0

    for j, pair in enumerate(pairs):
        i, right_index = [names.index(t) for t in pair]
        assert col(record["P"], j) == letters(names, pair)
        assert col(q, j) == [r[i] + r[right_index] for r in q]
        y = q[1][j] - g[j] + g[i] + g[right_index]
        assert (y % m if m else y) == 0
        witness = col(record["relations"], j)
        assert [u - v for u, v in zip(witness, opened(witness), strict=True)] == [
            (s == j) - q[0][j] * right[s] - q[1][j] * unit[s] for s in range(len(names))
        ]
        assert col(M, j) == [a + k * b for a, b in zip(col(S, j), h, strict=True)]
        for H in M, S:
            assert opened(col(H, j)) == [r[i] + r[right_index] for r in H]
            assert tally(q, col(H, j)) == tally(record["T"], col(q, j))


def test_main_example_and_both_cli_failures():
    a = command(FIVE, "c", "acc", "square", "3")
    b = command(FIVE, "c", "acc", "fill", "ababab", "acc")
    assert (a.returncode, b.returncode) == (0, 0)
    r = json.loads(a.stdout)
    assert r.pop("root") == 0 and r == json.loads(b.stdout)
    assert (r["m"], r["offset"], r["cell"], r["h"]) == (3, 5, [0, -3], [2, 1, 1, 2, 1])
    certify(r, FIVE, "c", "acc")
    assert r["M"] == [[11, 9, 10, 10, 9], [8, 3, 4, 5, 2], [1, 8, 6, 5, 9], [10] * 5, [5] * 5]
    for args in [("square", "1"), ("fill", "c", "acc"), ("lift", "0", "-1", "1", "0")]:
        bad = command(FIVE, "c", "acc", *args)
        assert bad.returncode == 1 and not bad.stdout and bad.stderr.startswith("impossible:")
    bad = command(FIVE, "acc", "c", "square", "3")
    assert bad.returncode == 2 and not bad.stdout and "not stationary" in bad.stderr


def test_permute_every_rule_and_reverse_both_children():
    for entries in permutations(FIVE.split(",")):
        rules = ",".join(x[:2] + x[2:][::-1] for x in entries)
        r = actions([rules, "co", "acco", "square", 3])
        assert r["m"] == 3 and r["T"] == [[0, -1], [3, 0]]
        certify(r, rules, "co", "acco")
    renamed = FIVE.translate(str.maketrans("abcof", "MLxyT"))
    r = actions([renamed, "x", "Mxx", "fill", "MLMLML", "Mxx"])
    certify(r, renamed, "x", "Mxx")
    assert r["cell"] == [0, -3] and r["m"] == 3


def test_detection_of_false_witnesses():
    for key in (
        "g",
        "U",
        "q",
        "V",
        "signed",
        "M",
        "relations",
        "h",
        "offset",
        "pile",
        "T",
        "m",
        "P",
    ):
        reader = actions([FIVE, "c", "acc", "square", 3])
        if key in ("offset", "m"):
            reader[key] += 1
        elif key in ("g", "U", "V", "h", "pile"):
            reader[key][0] += 1
        else:
            reader[key][0][1] += 1
        with pytest.raises(AssertionError):
            certify(reader, FIVE, "c", "acc")


@pytest.mark.parametrize("m", [*range(11), 17, 24, 46])
def test_levels_and_primitive_column(m):
    rules = ladder(m)
    item = actions([rules, "D", "AD", "lift", 4, 0, -m, 0])
    certify(item, rules, "D", "AD")
    assert item["m"] == m and len(item["names"]) == m + 6
    assert item["h"] == [2**m] * 6 + [2**i for i in range(m)]
    assert item["q"] == [
        [-1, 0, 1, 0, 0, 0] + [0] * m,
        [-1, -m - 1, 1, 0, 0, 1] + list(range(2, m + 2)),
    ]


def test_changed_marked_basis_and_all_the_leading_zeros():
    for e, w in [("c", "accccc"), ("accc", "acc"), ("ab", "acc")]:
        r = actions([FIVE, e, w, "choose", -2, 4])
        assert r["root"] == 2 and r["m"] == 3
        certify(r, FIVE, e, w)
    for m in (0, 1, 5):
        rules = ladder(m)
        for branch in [("lift", 0, 0, 0, 0), ("fill", "X", "X")]:
            r = actions([rules, "D", "AD", *branch])
            certify(r, rules, "D", "AD")
            assert r["offset"] == 1 and all(
                row == [n] * len(r["names"]) for row, n in zip(r["M"], r["h"], strict=True)
            )
    t = build.Diagonal([[0, 0, 0], [0, 0, 0]])
    assert len(t.kernel) == 3 and not any(t.preimage([0, 0], "bad"))
    with pytest.raises(build.Outside, match="bad"):
        t.preimage([0, 1], "bad")


@pytest.mark.parametrize(
    ("t", "n", "expected"),
    [(-3, 2, -2), (-6, 9, -3), (0, -4, -2), (0, 0, 0), (7, 0, 0), (3, -10, -2)],
)
def test_integer_roots_at_zero(t, n, expected):
    r = actions([ladder(0), "D", "AD", "choose", t, n])
    assert r["m"] == 0 and r["root"] == expected and r["T"][1][0] == 0
    certify(r, ladder(0), "D", "AD")


def test_outside_is_distinct_from_impossibility():
    for t, n in [(0, -2), (0, 1), (1, 3)]:
        with pytest.raises(build.Impossible):
            actions([ladder(0), "D", "AD", "choose", t, n])
    with pytest.raises(build.Impossible):
        actions([ladder(0), "D", "AD", "lift", 1, 0, -1, 1])
    for args in [[SQUARE, "A", "B"], [HEX, "A", "B"], [FIVE, "acc", "c"]]:
        with pytest.raises(build.Outside, match="not stationary"):
            actions([*args, "square", 3])
    for rules, e, w in [
        ("", "", ""),
        ("A=ABA", "A", "B"),
        ("A=BB,A=AA", "A", "A"),
        ("a=aa", "a", "a"),
        ("a=ab,b=bb", "a", "b"),
        ("a=aa,b=ba", "a", "b"),
        ("a=ab", "a", "b"),
        (FIVE, "", "acc"),
        (FIVE, "o", "acc"),
        (FIVE, "c", "acca"),
        (FIVE, "c", "zzz"),
        (FIVE, "cc", "acc"),
    ]:
        with pytest.raises(build.Outside):
            actions([rules, e, w, "square", 3])
    for rest in [
        ("square", 0),
        ("square", "+"),
        ("choose", 0),
        ("lift", 1, 2, 3, 4, 5),
        ("fill", "c", ""),
        ("inspect", 1, "0x2", 0, 1),
    ]:
        with pytest.raises(build.Outside):
            actions([FIVE, "c", "acc", *rest])
    for op in [(0, 0, 0, 0), (0, 1, 1, 0), (2, 0, 0, 2)]:
        assert actions([SEVEN, "D", "AD", "inspect", *op])["search"].startswith("outside")
    assert actions([SEVEN, "D", "AD", "inspect", 0, 1, 1, 0])["at_e"] == 1


def test_one_new_square_per_table():
    for z, c, op in [
        ("BD", [0, -1], [[0, -1], [1, 0]]),
        ("D", [0, 1], [[0, -1], [-1, 0]]),
        ("X", [0, 0], [[0, -1], [0, 0]]),
    ]:
        r = actions([SEVEN, "D", "AD", "fill", z, "AD"])
        certify(r, SEVEN, "D", "AD")
        assert r["cell"] == c and r["T"] == op
        assert tally(r["T"], [-1, 0]) == c
        assert tally(r["T"], [0, 1]) == [-1, 0]


def test_changed_orientation_and_every_tie():
    for b, c, d in product(range(1, 6), range(1, 6), range(-6, 7)):
        if d * d >= 4 * b * c:
            continue
        for s in (-1, 1):
            op = (0, -b * s, c * s, d * s)
            r = actions([SEVEN, "D", "AD", "inspect", *op])
            X, Y = r["bounds"]
            values = {
                (x, y): c * x * x + d * x * y + b * y * y
                for x in range(-X - 4, X + 5)
                for y in range(-Y - 4, Y + 5)
                if x or y
            }
            low = min(values.values())
            assert low == r["minimum"] and r["generates"] == (low == 1)
            assert r["starts"] == [list(z) for z in values if values[z] == low] and r["at_e"] == b
def test_sparse_openings_with_repeated_children():
    for n in (1, 2, 3, 5, 9, 22):
        # Include noncommuting signed columns. Repeated children count twice.
        pairs = [[(j + 1) % n, (j * 2 + 1) % n] for j in range(n)]
        opening = [[x.count(i) for x in pairs] for i in range(n)]
        signed = [[3*i - j*j + 5 for j in range(n)] for i in range(n)]
        before, after = build.opening_products(signed, pairs)
        assert before == build.product(signed, opening)
        assert after == build.product(opening, signed)
        assert n == 1 or before != after
    zero = actions([FIVE, "c", "acc", "inspect", 0, 0, 0, 0])
    assert zero["at_e"] == 0 and "minimum" not in zero
    assert zero["search"].startswith("outside")
