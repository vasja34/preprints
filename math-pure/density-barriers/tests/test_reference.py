"""Independent reference tests for density-barriers."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("reference", ROOT / "src/python/reference.py")
ref = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ref)


def test_full_reference_suite_and_controls_csv():
    summary = ref.verify_all()
    assert summary["global_map"] == (16_336_320, 99_792, 2_043_595_008_000, 8_423_415, 2_949_120, 128, 2187)
    assert len(summary["landmarks"]) == 12
    assert summary["torus"] == (118_515_151, 0, 0, 0, 96_071_532, 54_053_183, 41_966_564, 10_357)


def test_mod64_disjoint_phase_and_three_row_generation():
    a64 = ref.raw_binary_matrix(64)
    assert sum(a64[1]) == 4 and sum(a64[9]) == 4
    assert all(not (a64[1][s] and a64[9][s]) for s in range(64))
    assert ref.mod64_dyadic_bands(a64[1]) == [1, 2, 4, 16, 64]
    assert ref.mod64_dyadic_bands(a64[3]) == [1, 2, 4, 8]
    assert ref.mod64_dyadic_bands(a64[5]) == [1, 2, 4, 16, 32]


def test_jacobi_squarefree_vs_squareful():
    assert ref.jacobi_squareful_mass(35) < 1e-12
    assert ref.jacobi_squareful_mass(77) < 1e-12
    m539 = ref.jacobi_squareful_mass(539)
    assert abs(m539 - 13_020 / 290_521) < 1e-10
    assert m539 <= 1.0 / 11.0


def test_non_unit_homogenized_elimination():
    assert ref.hom_poly(25, 3, (-3, 1)) == 48
    assert ref.verify_elimination_witness(16, 5, 7, 1, 3, (-3, 1))
    assert ref.hom_poly(25, 3, (-9, 0, 1)) == 1_632
    assert ref.verify_elimination_witness(16, 5, 7, 1, 3, (-9, 0, 1))


def test_invalid_inputs_rejected():
    with pytest.raises(ValueError):
        ref.ceil_isqrt(-1)
    with pytest.raises(ValueError):
        ref.jacobi_symbol(3, 10)
    with pytest.raises(ValueError):
        ref.two_table_crt_decompose(6, 9, 100, 5)
    with pytest.raises(ValueError):
        ref.check_haar_and_tv((0, 0, 0), 0, 3, 6)
    with pytest.raises(ValueError):
        ref.local_clock_divisor(3)
