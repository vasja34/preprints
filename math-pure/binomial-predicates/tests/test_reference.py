"""Independent reference tests for binomial-predicates."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("reference", ROOT / "src/python/reference.py")
ref = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ref)


def test_landmark_table_and_all_pillars():
    rows, walsh = ref.verify_all()
    assert len(rows) == 15
    assert walsh == ((401, 449, 641), 14, 512, 512)


def test_boundary_collapse_distinctions():
    # Prime squares: unique collapse at N = 9
    for p in (2, 3, 5, 7, 11, 13):
        n = p * p
        collapsed = ref.binom_probe_exact(n, 2 * p) == 1
        assert collapsed == (p == 3)
        assert ref.boundary_collapse_predicate(n) == (p == 3)
    # Odd semiprimes: 35 survives, 85 collapses
    assert ref.binom_probe_exact(35, 10) == 6
    assert not ref.boundary_collapse_predicate(35)
    assert ref.binom_probe_exact(85, 10) == 1
    assert ref.boundary_collapse_predicate(85)
    # Even composites: 10 collapses, 14 survives
    assert ref.binom_probe_exact(10, 4) == 1
    assert ref.boundary_collapse_predicate(10)
    assert ref.binom_probe_exact(14, 4) == 8
    assert not ref.boundary_collapse_predicate(14)


def test_safe_window_rejects_unsafe_probe():
    with pytest.raises(ValueError, match="outside safe window"):
        ref.safe_oracle(9, 6)
    with pytest.raises(ValueError, match="outside safe window"):
        ref.safe_oracle(85, 10)


def test_invalid_inputs_rejected():
    for fn in (ref.min_fac, ref.factor_sharp, ref.factor_baseline):
        with pytest.raises(ValueError):
            fn(0)
        with pytest.raises(ValueError):
            fn(-5)
    with pytest.raises(ValueError):
        ref.binom_probe_exact(1, 0)
    with pytest.raises(ValueError):
        ref.boundary_collapse_predicate(1)
    with pytest.raises(ValueError):
        ref.verify_cyclic_cancellation(5, 7, (3, 3), t=1)
