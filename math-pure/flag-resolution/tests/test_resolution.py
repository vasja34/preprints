"""Independent finite checks of the article, exercise and comparison protocol."""
from fractions import Fraction as F
from hashlib import sha256
import importlib.util
from itertools import product
from math import comb, isqrt
from pathlib import Path
import subprocess

import pytest


src = Path(__file__).resolve().parents[1] / "src/python/reference.py"
spec = importlib.util.spec_from_file_location("reference", src)
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)


def test_directed_bounds():
    ref.checks()
    # Machin formula using alternating upper and lower partial sums.
    def atan(d, n):
        return sum(F((-1)**k, d**(2*k+1)*(2*k+1)) for k in range(n+1))
    lo, hi = 16*atan(5, 9)-4*atan(239, 4), 16*atan(5, 8)-4*atan(239, 5)
    assert 2*hi*F(398942, 10**6)**2 < 1 < 2*lo*F(398943, 10**6)**2
    assert F(1, 2)-F(398943, 10**6)*ref.primitive(10, F(2)) > F(227, 10000)
    assert F(1, 2)-F(398942, 10**6)*ref.primitive(17, F(3)) < F(14, 10000)
    assert 6*(F(227, 10000)-2*F(14, 10000)-F(18, 1000)) > F(1, 100)


def test_binary_witness():
    for n in range(1, 1025):
        plan = ref.plan(n)
        available = {1}
        for a, b in plan:
            assert a in available and b in available and a+b > max(available)
            available.add(a+b)
        assert max(available) == n <= 2**len(plan)
        assert len(plan) <= min(n-1, 2*(n.bit_length()-1))
    for n in (True, -1, 0, 4.1):
        with pytest.raises(ValueError):
            ref.plan(n)


@pytest.mark.parametrize("u", [F(0), F(1, 12), F(1, 16), F(1, 8), F(7, 113)])
def test_grid_exercise(u):
    weights = ref.ladder(u)
    assert sum(weights) == 1 and min(weights) >= 0
    assert weights[-1] == 6*u
    assert sum(w/(2*k) for k, w in enumerate(weights, 1)) == F(1, 4)
    def q(t):
        return [F(1, 2), F(1, 4), u, F(0)][min(t, 3)] if t >= 0 else 1-q(-t)
    for size in (1, 2, 3):
        for cuts in product(range(-3, 4), repeat=size):
            ranks = []
            for k in (1, 2, 3):
                lost = sum(2*j+1 < 2*a for j in range(-k, k) for a in cuts)
                ranks.append(F(max(0, 2*k-lost), 2*k))
            assert sum(w*r for w, r in zip(weights, ranks)) == ref.flat(cuts, q)


def test_impossible_reading():
    for u in (F(1, 6), F(1, 8)+F(1, 9999)):
        q = {1: F(1, 4), -2: 1-u, 3: 0}
        assert ref.flat((1, -2, -2), q.get) == F(1, 4)-2*u < 0
        with pytest.raises(ValueError):
            ref.ladder(u)
    for value in (F(-1), float("nan"), True):
        with pytest.raises(ValueError):
            ref.ladder(value)
    with pytest.raises(ValueError):
        ref.flat((), lambda x: 1)


@pytest.mark.parametrize("numbers", [(11, 5, 2), (8, 7, 4), (10, 5, 4), (9, 7, 4)])
def test_entire_window(numbers):
    x, y, z = drops = tuple(F(i, 40) for i in numbers)
    lo = max(F(0), y+z-x, 2*z-y)
    def q(t):
        return F(1, 2)-sum(drops[:t]) if t >= 0 else 1-q(-t)
    for v in (lo, (lo+z)/2, z):
        weights = ref.weights(drops, v)
        assert min(weights) >= 0 and sum(weights) == 1
        assert sum(weights[2:]) == 4*(y+z)-2*v
        assert sum(weights[3:6]) == 12*z-2*weights[6]
        for cuts in ref.QUERIES:
            average = sum(w*F(ref.window(i, cuts), ref.WINDOW[i][0]) for i, w in enumerate(weights))
            assert average == ref.flat(tuple(x for x in cuts if x != 2), q)
    for bad in (lo-F(1, 100), z+F(1, 100)):
        with pytest.raises(ValueError):
            ref.weights(drops, bad)
    with pytest.raises(ValueError):
        ref.weights((x, x, z), z)


def test_exception_by_point_enumeration():
    for p in (2, 3, 5):
        vectors = list(product(range(p), repeat=4))
        sizes = {}
        for x, y, z, t in vectors:
            lengths = []
            for eqs in ((x, y-z, t), (y, t, x-z), (z, t-x, x-y)):
                lengths.append(next((i for i, v in enumerate(eqs) if v % p), 3))
            for cuts in ref.QUERIES:
                if all(c == 2 or l >= c+2 for l, c in zip(lengths, cuts)):
                    sizes[cuts] = sizes.get(cuts, 0)+1
        assert sizes == {q: p**ref.window(3, q) for q in ref.QUERIES}


def test_exact_envelope_and_rejection():
    for m in (6, 18, 30):
        for y in range(-48, 49):
            # t = m+y/16. At the repeated quarter cut and the half cut the
            # unsigned positions are t/4, t/4 and t/2, in cell units.
            tick = 16*m+y
            excess = F(ref.excess(m, (-2*tick, -tick, -tick), 64), 64**3)
            assert excess == F(max(32-abs(y), 0)**2, 8*16**2)
    assert F(ref.excess(1, (-1, -1, -1), 3), 27) > F(1, 2)
    for args in ((0, (1, 2, 3)), (1, (0,)), (1, (0, 0, 0), 0), (1, (2.5, 1, 1))):
        with pytest.raises(ValueError):
            ref.excess(*args)


def test_mixed_dimension_budget():
    for d in range(6, 1201):
        m = d//6
        k = isqrt(m)
        j = 3*(m-k+1)
        assert j >= 3 and 2*(j+3*(k-1)) <= d
        assert F(2, 3)-F(k-1, 96*k) == F(21, 32)+F(1, 96*k)
    assert F(21, 16)/F(4, 3) == F(63, 64)


def test_output_lock():
    data = "".join(x for group in (ref.compact_grid(), ref.all_rows(), ref.phases())
                   for x in group).encode("ascii")
    assert data.count(b"\n") == 2379+63*3*7+comb(35, 3)+comb(59, 3)
    assert sha256(data).hexdigest() == "d5de9e92e2dd83491aa34bd3c71d391f3f2956e4694411ba82af046984da5d64"


@pytest.mark.parametrize("output", [b"bad\n", b"first\n", b"first\nnext\nextra\n"])
def test_broken_output_rejected(monkeypatch, output):
    monkeypatch.setattr(ref.subprocess, "run", lambda *a, **kw:
                        subprocess.CompletedProcess(a, 0, stdout=output))
    with pytest.raises(ValueError, match="differs"):
        ref.compare("dummy", b"first\nnext\n")
