"""Check the local experiment and its links to formal results."""
import csv
import io
from pathlib import Path
import subprocess
import sys
from pypdf import PdfReader

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import observations


def test_power_readings():
    for p in (2, 3, 5, 7):
        for h in range(1, 5):
            # Count the kernel and the image on the finite cyclic summand.
            m = p**h
            for exponent in range(7):
                a = -(p**exponent) * (p + 1)
                values = [(a * x) % m for x in range(m)]
                k, width = observations.readings(observations.valuation(p, a), h)
                assert values.count(0) == p**k
                assert len(set(values)) * p**width == m * p**exponent


def test_panel():
    for p in (2, 3, 5, 7):
        for tests in ([], [-1], [2, 3, 5, 7, 11], [2, -18, 25, 101, -p**7]):
            *panel, last = observations.compare(p, tests)
            assert all(row[5:7] == row[8:10] for row in panel)
            assert last[4] + 1 == last[3] == last[7]
            assert last[2] == p**last[3]
            assert last[5] + 1 == last[8] and last[6] + 1 == last[9]
    result = subprocess.check_output([sys.executable, "-IB", ROOT / "src/python/observations.py",
                                      "--depths", "2", "4", "3", "9", "27", "81"], text=True)
    values = list(csv.DictReader(io.StringIO(result)))
    assert [tuple(int(row[k]) for k in ("kernel_h","width_h","kernel_k","width_k")) for row in values] == [
        (1,2,1,2), (2,4,2,4), (2,5,3,6), (2,6,4,8), (2,5,3,6)]
    for args in ((1, [3]), (4, []), (3, [0]), (3, [2], (0, 1)), (5, [], (3, 3))):
        with pytest.raises(ValueError):
            list(observations.compare(*args))


def test_panel_does_not_print_partial_csv():
    for depth in ("9012", "1000000000"):
        job = subprocess.run([sys.executable, "-IB", "-X", "int_max_str_digits=4300",
                              ROOT / "src/python/observations.py", "--prime", "3",
                              "--depths", depth, str(int(depth)+1), "3"],
                             text=True, capture_output=True, timeout=15)
        assert job.returncode == 2 and not job.stdout
        assert "limit" in job.stderr and "Traceback" not in job.stderr


def test_driver():
    driver = ROOT / "src/build_and_publish.sh"
    help_text = subprocess.check_output(["bash", driver, "--help"])
    assert b"--quick" in help_text and b"--lean" in help_text
    for options in (["--unknown"], ["--quick", "--lean"]):
        assert subprocess.run(["bash", driver, *options], capture_output=True).returncode == 2


def test_proof_index():
    pages = len(PdfReader(ROOT / "absolute-shtuka.pdf").pages)
    with (ROOT / "src/lean/results.csv").open() as src:
        rows = list(csv.DictReader(src))
    assert len(rows) == 439
    assert len({r["lean_declaration"] for r in rows}) == 430
    for row in rows:
        assert 1 <= int(row["page"]) <= pages
        line = int(row["line"])
        assert line > 0
        code = (ROOT / row["source"]).read_text().splitlines()
        assert row["lean_declaration"].split(".")[-1] in code[line - 1]
