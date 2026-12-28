"""Validation at fixed margins and at a Gaussian step on the line."""

import importlib.util
from math import exp, pi
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location(
    "feedback", Path(__file__).resolve().parents[1] / "src/python/reference.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_extreme():
    assert [r.credit(t) for t in r.DECK] == [0]*4
    assert [r.distance(i, t) for i, t in enumerate(r.DECK)] == [18, 38, 38, 18]
    assert r.measure(r.DECK) == (112, True)


def test_three_choices():
    hold = [[v if i == j else 0 for j in range(4)] for i, v in enumerate(r.ROWS)]
    reverse = hold[::-1]
    assert r.measure(hold) == (0, True)
    assert r.measure(reverse) == (144, False)
    hold[0][0] = 2
    with pytest.raises(AssertionError):
        r.measure(hold)


def test_integer_counts():
    plain, marked = r.histogram()
    assert sum(plain) == 1367508 and sum(marked) == 320131
    assert plain[0] == marked[0] == 1
    assert plain[144] == 49 and marked[112] == 1 and sum(marked[113:]) == 0
    assert all(a >= b >= 0 for a, b in zip(plain, marked))
    assert not any(plain[i] for i in range(145) if i % 4)


def test_tail():
    m, distance, upper = r.median_test(1.34)
    assert m > .327 and distance > 1.23
    assert upper < -.0035


def test_rounding():
    assert abs(r.wrapped_cost(1)-.00004192306749) < 2e-13
    for c in (.8, 1., 1.2):
        assert r.wrapped_cost(c) > (2*c/pi*exp(-pi*pi/(2*c*c)))**2
    with pytest.raises(ValueError):
        r.wrapped_cost(0)


def test_low_branch():
    assert sum(1 for t in r.row_choices(6,r.ROWS)) == 84
    assert list(r.row_choices(6,(0,3,3,0))) == [(0,3,3,0)]


def test_gaussian_endpoint():
    (t, d), (s, e) = r.endpoint(320), r.endpoint(640)
    assert max(abs(t-s),abs(d-e)) < 2e-8
    assert 1.3853149 < d < 1.3853151
    assert 1.3353200 < t < 1.3353202
