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

def test_opposite_endpoints_and_zero_gains():
    for missing, budget, delivered in [(0, 6, 1), (3, 0, 0)]:
        steps, choices, price, shares = calc.greedy(calc.EDGE_TABLE, budget, [missing]*4)
        assert len(choices) == 1 and choices[0][1] == 1
        assert price == budget and shares == (delivered,)*4
        assert all(g > 0 for _, g, _ in steps)
    assert calc.greedy([0, 4], 3, [1])[-1] == (F(3, 4),)


def test_default_trace_and_changed_tie_order():
    steps, choices, price, gains = calc.greedy(calc.EDGE_TABLE, 3, [1]*4)
    assert steps == [(1, 3, F(1, 3)), (2, 2, F(1, 2)), (3, 1, 1)]
    assert choices == [(0, F(1, 3)), (1, F(1, 6)), (3, F(1, 2))]
    assert price == 3 and gains == (F(2, 3), F(5, 9), F(7, 18), F(7, 18))
    assert sum(gains, F()) / 4 == F(1, 2)
    steps, choices, price, gains = calc.greedy(calc.EDGE_TABLE, 4, [1, 0, 1, 1])
    assert steps[0] == (2, 3, 0) and steps[1] == (1, 2, F(1, 2))
    assert choices == [(2, F(1, 2)), (3, F(1, 2))]
    assert price == 4 and gains == (F(2, 3), 1, F(1, 2), F(1, 2))


def test_independent_symbols_preserve_every_fraction():
    values = [2*s.bit_count() for s in range(8)]
    steps, _, cost, gains = calc.greedy(values, 3, [F(1, 2), 1, F(3, 2)])
    assert [t for _, _, t in steps] == [F(1, 4), F(1, 2), F(3, 4)]
    assert cost == 3 and gains == (F(3, 4), F(1, 2), F(1, 4))


def test_feasibility_and_invalid_tables_are_distinct():
    rejected = invoke("prefix", 3, 0, 0, 0, 0)
    assert rejected.returncode and "Subset (1, 2) requires 5, budget 3" in rejected.stderr
    with pytest.raises(ValueError, match="Subset .* requires 4"):
        calc.greedy(calc.EDGE_TABLE, 3, [1, 0, 1, 1])
    with pytest.raises(ValueError, match="Submodularity"):
        calc.greedy([0, 1, 1, 3], 3, [0, 0])
    with pytest.raises(ValueError, match="Decreasing"):
        calc.greedy([0, 1, 1, 0], 3, [0, 0])
    with pytest.raises(ValueError, match="Residuals"):
        calc.greedy(calc.EDGE_TABLE, 6, [0, 0, 4, 1])


def test_independent_maximization_over_all_subspaces():
    A, B = calc.spaces()
    assert A == ([0, 2, 4, 6, 8, 10, 12], [(0, 0), (6, 12)], F(1, 2))
    assert B == ([0, 2, 5, 8, 9, 10, 12], [(0, 0), (3, 8), (6, 12)], F(5, 9))


def test_size_eight_and_boundary_of_calculator():
    D, d, A, B, types = calc.blocks(8, 3)
    assert (D, d, A, B) == (56, 21, F(3, 8), F(307, 630))
    assert types == [(3, 4, 4), (4, 3, 1), (5, 2, 0), (6, 1, 0)]
    assert calc.profile(8, 3, 2, types) == (36, 6)
    assert calc.blocks(8, 4)[3] == F(209, 350)
    assert calc.best_common(8, 3, F(2, 3)) == (F(25, 56), 25)
    assert calc.best_common(4, 2, F(2, 3)) == (F(1, 2), 3)
    assert calc.best_common(256, 6, 1) == (1, comb(256, 6))
    assert calc.best_common(256, 6, 0) == (0, 0)
    with pytest.raises(ValueError, match="nonempty"):
        calc.profile(8, 3, 0, types)
    assert invoke("blocks", 8, 7).returncode
    good = invoke("blocks", 8, 3, "2/3")
    assert good.returncode == 0 and "ratio=1228/945" in good.stdout
