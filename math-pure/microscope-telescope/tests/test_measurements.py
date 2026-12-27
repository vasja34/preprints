"""Falsification and cross-checks of the printed comparisons."""
import csv
from fractions import Fraction as F
from hashlib import sha256
import io
import os
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import reference as r  # noqa: E402


def test_preparations_and_change_of_chart():
    from itertools import product
    words = list(product(range(2), repeat=3))
    a = [(x, y, x ^ w) for x, y, w in words]
    b = [(x, y, x ^ y) for x, y, w in words]
    assert len(set(a)) == 8 and len(set(b)) == 4
    for t in (a, b):
        for skip in range(3):
            pairs = [row[:skip] + row[skip+1:] for row in t]
            assert sorted(pairs) == sorted(list(product(range(2), repeat=2)) * 2)
    assert all((x ^ y ^ w) ^ w == x ^ y for x, y, w in words)
    # The two retained-coordinate partitions differ.
    assert (0, 1, 1) in a and a[0][1:] != a[4][1:]


@pytest.mark.parametrize("h", [2, 3, 4, 9])
def test_every_address(h):
    addresses = set(r.addresses(h))
    assert len(addresses) == 102*h
    differences = []
    for address in addresses:
        assert r.pool(h, address, "AB", False) == r.pool(h, address, "BA", False)
        ab, ba = [r.pool(h, address, name, True) for name in ("AB", "BA")]
        if ab != ba:
            differences.append(address)
            assert (ba - ab).bounds() == (F(43, 1536), F(195, 1536))
        if address != r.key(h):
            for p in (r.BASE, r.RAISED):
                assert r.read(h, address, "A", p) == r.read(h, address, "B", p)
    assert differences == [r.Address("XYZ", h, 1, 5)]
    assert r.scaled_loss(h, "AB") == (259, 387)
    assert r.scaled_loss(h, "BA") == (192, 216)


def test_first_unit_and_reference():
    for c in "AB":
        totals = [r.read(2, r.Address("XYZ", 2, j, j), c, r.BASE) for j in range(6)]
        assert totals == [r.Reading(F(i)) for i in (0, 1, 2, 3, 4, 3)]
        survivor = r.read(2, r.key(2), c, r.BASE)
        bare = r.read(2, r.Address("XYZ", 2, 4, 4), c, r.BASE, anchor=False)
        assert bare + survivor == r.Reading(F(3))
    assert r.read(2, r.key(2), "A", r.BASE).bounds() == (F(7, 8),)*2
    assert r.read(2, r.key(2), "B", r.BASE).bounds() == (F(3, 4), F(5, 6))
    assert r.read(3, r.key(3), "A", r.BASE).c == F(11, 8)
    assert r.read(3, r.key(3), "B", r.BASE).bounds()[1] == F(4, 3)
    assert r.rank("RYZ", "A", r.BASE) == r.Reading()
    assert r.rank("RY", "A", r.RAISED).c == F(1, 16)
    assert r.rank("", "A", r.BASE).c == 1


def test_exact_and_inexact_display():
    for h in (2, 7):
        for order, loss in (("AB", 259), ("AB", 300), ("AB", 387), ("BA", 192), ("BA", 216)):
            z = h - F(loss, 1536)
            assert r.decode(h, z) == order
            err = F(43, 3072) - F(1, 10**12)
            for sign in (1, -1):
                assert r.decode(h, z + sign * err, err) == order
        for loss in (0, 191, 217, 230, 258, 388):
            assert r.decode(h, h - F(loss, 1536)) == "reject"
        tie = h - F(475, 3072)
        assert r.decode(h, tie, err) == "reject"
        with pytest.raises(ValueError, match="error"):
            r.decode(h, tie, F(43, 3072))
    assert r.guarantee(F(1, 3)) == F(1, 6)
    assert r.guarantee(F(1, 2)) == r.guarantee(F(1, 6)) == F(1, 8)
    assert r.guarantee(F(1, 4)) == F(5, 32)


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5, 8, 9, 17])
def test_schedule_with_errors(n):
    h = 3
    schedule = list(r.masks(n))
    assert len(schedule) == (n - 1).bit_length()
    for pos in range(n):
        for sign in (1, -1):
            sums = []
            for mask in schedule:
                value = F()
                for j in range(n):
                    p = F(1, 8) if j in mask else F(1, 2)
                    if j == pos:
                        t = F(1, 64) if j in mask else F(1, 6)
                    else:
                        t = p**3
                    value += F(h, 2) - t
                sums.append(value + sign*(F(43, 3072) - F(1, 10**12)))
            assert r.identify(h, n, sums) == pos


def test_refusals():
    a = r.Address
    for x in (a("YZX", 2, 1, 5), a("ZZ", 1, 2, 3), a("", 1, 1, 3),
              a("XYZ", 0, 1, 5), a("XYZ", 3, 1, 5), a("XYZ", 1, 4, 2)):
        with pytest.raises(ValueError):
            r.read(2, x, "A", r.BASE)
    for b in (F(0), F(1), F(-1)):
        with pytest.raises(ValueError):
            r.guarantee(b)
    with pytest.raises(ValueError):
        r.read(2, r.key(2), "A", F(1, 3))
    with pytest.raises(ValueError):
        list(r.addresses(1))
    with pytest.raises(ValueError):
        r.identify(2, 5, [F(0)])
    refs = [r.reference(2, 5, len(mask)) for mask in r.masks(5)]
    with pytest.raises(ValueError, match="unused"):
        r.identify(2, 5, refs)
    with pytest.raises(ValueError, match="tied"):
        r.identify(2, 5, [x-F(85, 3072) for x in refs])


def test_modular_elimination_against_symbolic_scan():
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT/"src/rust/target"))
    binary = target/"release/microscope-telescope-controls"
    assert binary.is_file(), "Build the release control using src/verify_results.sh --quick"
    data = subprocess.check_output([binary])
    seen = set()
    example = {}
    for row in csv.DictReader(io.StringIO(data.decode("ascii")), delimiter="\t"):
        h, d = int(row["h"]), int(row["d"])
        anchor = row["anchor"] == "true"
        p = r.RAISED if row["raised"] == "true" else r.BASE
        address = r.Address(row["panel"].strip("-"), *(int(row[k]) for k in ("k", "i", "j")))
        symbolic = r.read(h, address, "A" if d == 3 else "B", p, anchor=anchor)
        assert symbolic.evaluate(F(d, 24), F(d, 1536)) == F(int(row["units"]), 1536), row
        label = h, d, p, anchor, address
        assert label not in seen
        seen.add(label)
        if h == 2 and anchor and address == r.key(2) and d in (3, 4):
            example[d, p == r.RAISED] = int(row["units"])
    assert example[3, False] + example[4, False] == 2624
    for left, right, shown, order in [(3, 4, 2813, "AB"), (4, 3, 2876, "BA")]:
        assert example[left, True] + example[right, False] == shown
        assert r.decode(2, F(shown, 1536)) == order
    reference = []
    readings = []
    for mask in r.masks(5):
        reference.append(sum(example[3, i in mask] for i in range(5)))
        readings.append(sum(example[4 if i == 2 else 3, i in mask] for i in range(5)))
    assert reference == [6909, 7098, 7098] and readings == [6845, 7097, 7034]
    assert r.identify(2, 5, [F(q, 1536) for q in readings]) == 2
    expected = {(h, d, p, anchor, addr)
                for h in (2, 3) for d in range(3, 7) for p in (r.BASE, r.RAISED)
                for anchor in (True, False)
                for addr in (r.addresses(h) if anchor else [r.Address("XYZ", h, 4, 4)])}
    assert seen == expected and len(seen) == 4096
    assert sha256(data).hexdigest() == "ffd2c3aeca6213413496911eba3de2ee53aa0d852e5614817fb7055d5c16a58d"


def test_finite_common_witness():
    """Triplicate the 1536 axes to make a common H with the exact central losses."""
    from itertools import product
    sectors = []
    for d in (3, 4):
        axes = [(bits, tags, rep, copy) for bits in product((0, 1), repeat=3)
                for tags in product(range(4), repeat=3)
                for rep in range(d if sum(bits) % 2 else 6-d) for copy in range(3)]
        assert len(axes) == 4608
        selected = [a for a in axes if sum(a[0]) == 3 or sum(a[0]) == 2 and a[3] < 2]
        if d == 4:
            union = F(sum(sum(a[0]) > 0 for a in axes), len(axes))
            assert union == F(11,12) > F(5,6) == F(2,3) + 3*(F(1,2)-F(4,9))
            assert len(selected) == 1536
            assert [sum(a[0][j] == 0 for a in selected) for j in range(3)] == [256]*3
        for raised, count in [(False, 64*d), (True, d)]:
            triple = sum(all(bits) and (not raised or not any(tags)) for bits, tags, _, _ in axes)
            assert triple == 3*count
        block = {}
        for bits, tags, _, _ in axes:
            x, y, z = bits
            counts = block.setdefault((y, tags), [0]*4)
            counts[2*x+z] += 1
        for a, b, c, e in block.values():
            assert b == c  # graph generators use matched pairs
            assert (c+e, a+b) == (18, 18)  # X axes and reference form a basis
        sectors.append({k: (c+e, a+b) for k, (a,b,c,e) in block.items()})
    assert sectors[0] == sectors[1]
