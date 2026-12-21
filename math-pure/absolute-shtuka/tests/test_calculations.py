"""Independent comparisons for every shipped calculation. Run from the paper root."""
import csv
import math
import os
import subprocess
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import pytest

PAPER = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PAPER / "src/python"))
import reference as ref

REFERENCE = PAPER / "src/rust/controls"
VIS = PAPER / "visualizations"
RUST = Path(os.environ.get("CARGO_TARGET_DIR", PAPER / "src/rust/target")).resolve()
BIN = RUST / "release/shtuka-finite"


def rows(path):
    with path.open() as source:
        table = csv.reader(source)
        next(table)
        return [tuple(map(int, row)) for row in table]


@pytest.mark.parametrize("mode,fixture", [
    ("operations", VIS / "operations.csv"),
    ("lines", VIS / "lines.csv"),
    ("grid", REFERENCE / "periods/data/torus.csv"),
    ("extension", REFERENCE / "finite/data/extension.csv"),
])
def test_rust_matches(mode, fixture):
    assert subprocess.check_output([BIN, mode]) == fixture.read_bytes()


def test_argument_error():
    result = subprocess.run([BIN, "unsupported"], check=False, capture_output=True)
    assert result.returncode == 2 and result.stderr.startswith(b"usage:")


def test_sources():
    for name, data in ref.generate().items():
        assert (VIS / name).read_bytes() == data.encode("utf-8")


def test_f4():
    for x in range(4):
        assert ref.mul(x, 0) == 0
        assert ref.mul(x, 1) == x
        if x:
            assert ref.mul(x, ref.mul(x, x)) == 1
    assert ref.line(2, 2, 1)[3:] == (0, 1, 0, 1)
    assert ref.line(1, 2, 1)[3:] == (3, 2, 1, 1)
    counts = Counter(s for s, _, _, _, _, r, t in rows(VIS / "lines.csv") if r != t)
    assert counts == {2: 6, 3: 6}
    data = list(ref.extension())
    assert len(data) == 1792
    assert data == rows(REFERENCE / "finite/data/extension.csv")
    failures = Counter(k for _, k, r, t, _, _ in data if r != t)
    assert failures == {2: 30, 3: 30}


def test_tail_and_threshold():
    samples = rows(VIS / "tails.csv")
    assert [t[:2] for t in samples] == rows(REFERENCE / "periods/data/window.csv")
    previous = 1
    assert len(samples) == 601
    for j, (index, millionths, b, half) in enumerate(samples, -300):
        assert index == j
        low, high = ref.bounds(j)
        assert 0 < low <= high < previous
        assert high-low < F(1, 10**16)
        assert ref.rounded(low, high) == millionths
        assert ref.rounded(low / 2, high / 2, 7) == half
        assert abs(math.erfc(j/(100*math.sqrt(2)))/4 - half/1e7) < 5e-8
        previous = low
        # A separate floating-point check at much looser tolerance.
        assert abs(math.erfc(j/(100*math.sqrt(2)))/2 - millionths/1e6) < 5e-7
        assert abs(j/100*math.sqrt(math.log(2))-b/1e6) < 5e-7
        assert samples[300-j][1:] == (10**6-millionths, -b, 5*10**6-half)
    assert ref.bounds(0) == (F(1, 2), F(1, 2))
    assert samples[200:401:100] == [(-100,841345,-832555,4206724), (0,500000,0,2500000), (100,158655,832555,793276)]


@pytest.mark.parametrize("args", [
    (ref.bounds, -301), (ref.threshold, 301), (ref.bounds, True),
    (ref.field, -1), (ref.field, 4), (ref.field, 2.0), (ref.field, True),
    (ref.atan_inverse, 1), (ref.sqrt_bounds, F(-1), F(1)),
    (ref.image_rank, (0,0,0,0), -4), (ref.image_rank, (0,0), 0),
])
def test_bad_domains(args):
    with pytest.raises(ValueError):
        args[0](*args[1:])


def test_ambiguous_rounding():
    with pytest.raises(ArithmeticError):
        ref.rounded(F(0), F(1, 10**6))
    with pytest.raises(ArithmeticError):
        ref.rounded(F(1, 2*10**6), F(1, 2*10**6))


def test_grid_orbits():
    remaining = {(i,j) for i in range(4) for j in range(6)}
    for start in (0,1):
        orbit = {(n%4,(n+start)%6) for n in range(12)}
        assert len(orbit) == 12 and orbit <= remaining
        assert {(i-j)%2 for i,j in orbit} == {start}
        remaining -= orbit
    assert not remaining
