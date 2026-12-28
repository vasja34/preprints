from fractions import Fraction as F
from math import comb
from pathlib import Path
import runpy
import subprocess
import sys
from types import SimpleNamespace

import pytest

FILE = Path(__file__).resolve().parents[1] / "src/python/reference.py"
calc = SimpleNamespace(**runpy.run_path(str(FILE)))


def invoke(*arguments):
    return subprocess.run([sys.executable, "-IB", str(FILE), *map(str, arguments)],
                          capture_output=True, text=True, timeout=25)

def test_lights_from_first_and_second_counts():
    assert calc.failures(4, "1/2") == {0: F(1, 6), 2: F(1, 2), 3: F(1, 3)}
    assert calc.failures(6, "1/2") == {0: F(1, 8), 3: F(1, 2), 4: F(3, 8)}
    for n in range(2, 19):
        for p in [F(1, 12), F(1, 3), F(1, 2), F(3, 4), F(8, 9)]:
            mass = calc.failures(n, p)
            assert mass[0] >= (1-p)**n
            assert sum(mass.values()) == 1
            assert sum(comb(i, 2)*x for i, x in mass.items()) == comb(n, 2)*p**2
            # Every constant quadratic with adjacent positive roots gives a bound.
            assert all(mass[0] <= 1 - n*p*(2*k-(n-1)*p)/(k*(k+1)) for k in range(1, n))
    assert invoke("lights", 1, "1/2").returncode


def test_opposite_endpoint_laws_and_all_small_events():
    from itertools import product
    a, b = calc.counts(8, 3, "1/8")
    assert a[0] == F(21, 64) and b[0] == F(203, 512)
    # Choose positions uniformly at the given count. Check the actual atom laws.
    for mass in (a, b):
        for pattern in product([0, 1], repeat=3):
            r = sum(pattern)
            got = sum(x * comb(5, j-r) / comb(8, j)
                      for j, x in enumerate(mass) if 0 <= j-r <= 5)
            assert got == F(1, 8)**r * F(7, 8)**(3-r)
    assert calc.counts(8, 4, "1/8")[0][0] >= calc.counts(8, 4, "1/8")[1][0]
    assert calc.counts(8, 8, "1/8")[0] == calc.counts(8, 8, "1/8")[1]
    assert calc.counts(8, 3, 0)[0][0] == 1
    assert calc.diameter(8,3,"1/8") == ((1,3), F(11,32))
    assert calc.diameter(8,3,"1/6")[1] == F(22,27)
    assert calc.diameter(8,8,"1")[1] == 0
    assert invoke("counts", 8, 3, "1/5").returncode


def test_cube_triples_and_the_parity_event():
    rows = calc.cube()
    assert rows[15] == (F(1,16), F(1,80))
    assert rows[23] == (F(0), F(1,80))
    for n in range(3, 15):
        for h in range(2, n):
            for p in (F(0), F(1, 2*n), F(1, n), F(1, n-h+1)):
                a,b = calc.counts(n,h,p)
                _, total = calc.diameter(n,h,p)
                # Evaluate every labelled subset for the small instances.
                if n <= 9:
                    diffs = [(a[k]-b[k])/comb(n,k)
                             for k in (mask.bit_count() for mask in range(1<<n))]
                    assert sum(x for x in diffs if x > 0) == total
                assert 0 <= total <= 1


def test_trees_and_all_short_multiplicities():
    assert calc.tree(3, 3) == (0, 0, 0)
    assert calc.tree(3, 4) == (1, F(1, 8), F(1, 8))
    assert calc.tree(4, 6) == (2, F(1, 9), F(2, 9))
    assert calc.all_orders() == (494, 508, F(1, 8))
    assert invoke("tree", 5, 4).returncode


def test_interval_operations_and_refusals():
    x = calc.Interval(F(-2), F(3))
    assert x*x == calc.Interval(F(-6), F(9))
    assert x/F(2) == calc.Interval(F(-1), F(3, 2))
    with pytest.raises(ValueError, match="denominator"):
        calc.as_interval(1) / x
    with pytest.raises(ArithmeticError, match="Reversed"):
        calc.Interval(F(2), F(1))
    with pytest.raises(ValueError, match="density calculator"):
        calc.exp_pos(F(8193))
    assert calc.exp_pos(F(0)).lo == 1
    assert F("3.14159265358979323846264338327950288419716939937510") < calc.PI.lo
    assert calc.PI.hi < F("3.14159265358979323846264338327950288419716939937511")
    root = calc.sqrt_i(F(2))
    assert root.lo**2 <= 2 <= root.hi**2
    for x in [F(1, 7), F(-1, 3), F(9, 10**60)]:
        lo, hi = map(F, str(calc.as_interval(x)).strip("[]").split(", "))
        assert lo <= x <= hi


def test_two_bills_and_a_failed_estimate():
    def bound(h, w):
        return calc.certify(256, h, "2/5", 24, w, "18.2")
    a, b, c, d = bound(3, 19), bound(3, "18.95"), bound(4, 19), bound(4, "18.75")
    assert [calc.decision(row) for row in (a,b,c,d)] == [
        "SEPARATED", "SEPARATED", "INCONCLUSIVE", "SEPARATED"]
    for i, row in enumerate((a, b)):
        ceilings = [(1, 991, 6596), (1, 2564, 1135)][i]
        for key, limit in zip(("Uu", "Uw", "extra"), ceilings):
            assert 10**6 * row[key].hi < limit
        assert row["Lv"].lo > 1360 and row["Ld"].lo > 2980
    assert a["P"] == b["P"] == c["P"] == d["P"]
    assert a["P"].hi < F("0.00361")
    assert a["Uw"].hi < b["Uw"].lo and b["F"].hi < a["F"].lo
    assert c["F"].lo > 1500 and d["F"].hi < F("0.823")
    bad = invoke("certify", 256, 3, "0.4", 24, 28, "18.2")
    assert bad.returncode and "must be positive" in bad.stderr
    good = invoke("certify", 256, 4, "0.4", 24, 19, "18.2")
    assert good.returncode == 0 and good.stdout.endswith("INCONCLUSIVE\n")
