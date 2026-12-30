"""Test both command-line interfaces and check the printed numerical claims."""

import csv
from collections import Counter
from math import gcd
import os
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import reference
import pricing
import readings


@pytest.fixture(scope="module")
def rust(tmp_path_factory):
    table = os.environ.get("CARGO_TARGET_DIR")
    if not table:
        dst = tmp_path_factory.mktemp("cargo")
        subprocess.run(
            ["cargo", "build", "--release", "--locked", "--offline", "--target-dir", dst],
            cwd=ROOT / "src/rust",
            check=True,
        )
    else:
        dst = Path(table)
    binary = dst / "release/arithmetic-laws-controls"
    assert binary.is_file(), "Build the release controls first or unset CARGO_TARGET_DIR"
    return binary


def paired(binary, args, expected=0):
    calls = [[str(binary)], [sys.executable, "-IB", "src/python/reference.py"]]
    checked = []
    for prefix in calls:
        p = subprocess.run([*prefix, *args.split()], capture_output=True, cwd=ROOT, timeout=30)
        assert p.returncode == expected, (args, p.stderr)
        assert bool(p.stderr) == (expected != 0) and bool(p.stdout) == (expected == 0)
        checked.append(p.stdout or p.stderr)
    assert checked[0] == checked[1]
    return checked[0].decode("ascii")


@pytest.mark.parametrize(
    "args",
    [
        "--choose 0 0 1",
        "--choose 1 -3 7",
        "--choose 3 0 1",
        "--choose 5 0 1",
        "--choose 47 +03 256",
        "--choose 48 -28 255",
        "--choose 1 -31 256",
        "--lift 0 0 0 0 0",
        "--lift 0 4 -3 0 1",
        "--lift 48 256 -256 240 -256",
        "--lift 48 -256 256 -240 -256",
        "--lift 48 -256 256 240 256",
        "--inspect 3 1 -2 3 -1",
        "--inspect 3 -1 2 -3 1",
        "--inspect 3 -9 -2 45 9",
        "--inspect 1 -255 -255 256 255",
        "--inspect 1 0 1 -1 0",
        "--inspect 1 0 1 -1 -1",
        "--cost 8 0 15 3",
        "--cost 1 0 1 1",
        "--cost 48 0 240 16",
        "--cost 48 0 192 16",
        "--cost 4 0 4 3",
        "--cost 7 -1 1 2",
        "five",
    ],
)
def test_queries(rust, args):
    out = paired(rust, args)
    if out.startswith("No admissible"):
        _, m, t, n = args.split()
        assert all((x * x - int(t) * x + int(n)) % int(m) for x in range(int(m)))
        return
    result = list(csv.DictReader(out.splitlines()))
    assert result
    if args.startswith("--inspect"):
        a, b, c, d = map(int, args.split()[2:])
        q = result[0]
        assert int(q["content"]) == gcd(b, c, d - a)
        assert int(q["at_e"]) == abs(b)
        assert int(q["minimum"]) > 0
    elif args.startswith("--cost"):
        if args == "--cost 8 0 15 3":
            assert [int(q["known"]) for q in result] == [3, 1, 1, 3]
            assert {q["withheld"] for q in result} == {"5"}
        if args == "--cost 4 0 4 3":
            assert [int(q["known"]) for q in result] == [0, 2]
            assert {q["withheld"] for q in result} == {"2"}
    else:
        assert len(result) == (5 if args == "five" else 6 + int(args.split()[1]))
        r = result[0]
        a, b, c, d = [int(r[k]) for k in "abcd"]
        if args.startswith("--choose"):
            requested_t, requested_n = map(int, args.split()[2:])
            assert b == -1 and a + d == requested_t and a * d - b * c == requested_n


@pytest.mark.parametrize(
    "args",
    [
        "missing",
        "indices abc",
        "--choose",
        "--choose -1 0 1",
        "--choose 49 0 1",
        "--choose 1 -32 256",
        "--choose 1 0 -256",
        "--cost 0 0 1 2",
        "--cost 3 0 1 4",
        "--cost 3 0 9 0",
        "--cost 48 0 240 17",
        "--cost 2 1 1 2",
        "--cost 5 -1 1 2",
        "--inspect 0 1 0 0 1",
        "--inspect 1 0 1 1 0",
        "--inspect 3 0 -1 1 0",
        "--lift 1 -257 1 2 3",
        "--lift 1 1 257 2 3",
        "--lift 0 0 0 -1 0",
        "--lift 1 00x 0 1 0",
        "--choose 1 + 1",
        "--choose 1 1.0 1",
        "--choose 5 3 2_0",
    ],
)
def test_rejections(rust, args):
    assert paired(rust, args, 2)


def fixture(name):
    with (ROOT / "src/data" / (name + ".csv")).open(newline="") as stream:
        return list(csv.DictReader(stream))


def test_control_totals():
    assert set(reference.CONTROLS) == {f.stem for f in (ROOT / "src/data").glob("*.csv")}
    assert sum(len(fixture(name)) for name in reference.CONTROLS) == 38640
    assert len(fixture("laws")) == 4225 and sum(int(r["legal"]) for r in fixture("laws")) == 1079
    assert len(fixture("spectrum")) == 6272 and len(fixture("levels")) == 97
    assert len(fixture("rules")) == 15360 and len(fixture("marked")) == 48
    rows = fixture("indices")
    assert len(rows) == 2619 and sum(int(r["roots"]) for r in rows) == 5951

    def classify(row):
        if int(row["at_e"]) == 1:
            return "given"
        if int(row["minimum"]) == 1:
            return "different"
        return "content" if int(row["content"]) > 1 else "primitive"

    assert Counter(map(classify, rows)) == {
        "given": 469,
        "different": 195,
        "content": 395,
        "primitive": 1560,
    }
    assert all(int(r["new_at_e"]) == 1 for r in rows)
    outcomes = fixture("decisions")
    sizes = {tuple(r[c] for c in ["m", "t", "n", "H"]): int(r["classes"]) for r in outcomes}
    assert (len(outcomes), len(sizes), sum(sizes.values())) == (1662, 948, 5220)
    assert {
        int(r["line"]): int(r["minimum"]) for r in rows if int(r["line"]) in (132, 395, 403)
    } == {132: 1, 395: 2, 403: 3}


def test_bad_bytes():
    with pytest.raises(ValueError, match="line 2"):
        reference.compare("test", b"a\n1\n", b"a\n2\n", "changed")
    with pytest.raises(ValueError, match="line endings"):
        reference.compare("test", b"a\n1\n", b"a\n1", "short")


def test_same_fee_and_extra_answers():
    for t, n in [(-1, 3), (2, 7), (-3, 9), (0, 11)]:
        for m in range(1, 10):
            matrix = list(pricing.representatives(m, t, n, 5))
            if not matrix:
                continue
            known, withheld = pricing.optimum(matrix, m, 5)
            for row in pricing.prices(m, t, n, 5, exhaustive=False):
                assert row[6] == known[row[5]] and row[8] == withheld
    assert readings.search([0, -3, 3, 0])[-2:] == (3, 3)
    assert readings.search([0, -1, 9, 0])[-2:] == (1, 1)
    assert readings.search([-9, -2, 45, 9])[-2:] == (2, 2)
