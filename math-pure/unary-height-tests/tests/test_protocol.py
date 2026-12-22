"""Independent numerical checks on grids, transcripts and the coordinate experiment."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src/python"))
from compiler import Form, Matrix, Plan, add, compile_word, cut, move, seed, unit
from finite_model import CountingModel, inspect_lists, joined, product_term, two_marks
from protocol import Bit, adaptive, bisect, grid, interval_reply
from reference import plane_counts


def test_independent_plane_counts_against_both_compiled_orders():
    # For fixed U all planes with the same intersection dimension give the
    # same two counts. Use the coordinate representative only in the compiler.
    expected = {}
    for dim in (0, 1, 2):
        model = two_marks(dim)
        expected[dim] = {
            name: tuple(len(model.run(u)) for u in compile_word(product_term(), order, level=1).front)
            for name, order in (("z", (0, 1)), ("x", (1, 0)))
        }
    for a, b in combinations(range(1, 16), 2):
        size = len({0, 4, 8, 12} & {0, a, b, a ^ b})
        assert plane_counts(f"{a:04b}", f"{b:04b}") == expected[size.bit_length()-1]


@pytest.mark.parametrize("a,b", [("0000","0010"), ("1000","1000"), ("111","0001"), ("1012","0010")])
def test_reference_rejects_bad_plane_input(a, b):
    with pytest.raises(ValueError):
        plane_counts(a, b)


def test_two_binary_planes_exact_sets_and_fibres():
    # Independent representation. Bits 0,1 of a four-bit integer represent U.
    for t in (0, 1, 2):
        u = set(range(4))
        v = {x << (2-t) for x in u}
        xz = {(x, x ^ y) for x, y in product(u, v)}
        count = 1 << (4-t)
        assert len(xz) == 16 and len(u & v) == 1 << t
        assert len({z for _, z in xz}) == count
        assert {x for x, z in xz if z == 0} == u & v
        assert {z for x, z in xz if x == 0} == v
        model = two_marks(t)
        def pack(row):
            return sum(int(b) << i for i, b in enumerate(row))

        x = product_term()
        assert {(pack(row[:4]), pack(row[4:])) for row in model.run(x)} == xz
        assert {pack(row) for row in model.run(joined())} == {z for _, z in xz}
        assert model.height(joined()) == Q(-t, 4)
        assert model.height(x) == -1
        for order in ((0, 1), (1, 0)):
            plan = compile_word(x, order, level=1)
            expected = (Q(-t, 4), Q(t-4, 4)) if order[-1] == 1 else (Q(-1, 2),)*2
            assert tuple(map(model.height, plan.front)) == expected
            assert tuple(map(model.height, plan.back)) == (-1, -1, 0, 0)


def test_all_pairs_and_orders():
    comparisons = 0
    for ta, tb in product(range(3), repeat=2):
        a, b = two_marks(ta), two_marks(tb)
        for word, order in ((joined(), None), (product_term(), (0, 1)), (product_term(), (1, 0))):
            plan = inspect_lists(word, a, b, order)
            d, m = len(plan.front), len(plan.back)
            gap = a.height(word) - b.height(word)
            for k in range(1, 8):
                for mode in ("grid", "adaptive"):
                    comparisons += 1
                    if mode == "grid":
                        r = grid(plan, k, a.yes, b.yes)
                        assert len(r.source) == len(r.target) == (d+m)*(2*k+1)
                        assert r.source[0].q == -1 and r.source[-1].q == 1
                        radius = Q(1, k)
                    else:
                        r = adaptive(plan, k, a.yes, b.yes)
                        assert len(r.source) == (d+m)*k and len(r.target) <= d+m
                        radius = Q(1, 2**k)
                    if r.witness:
                        i, q = r.witness.index, r.witness.q
                        assert Bit(i, q, True) in r.source
                        assert Bit(i, q, False) in r.target
                        assert b.height(plan.words[i]) <= q < a.height(plan.words[i])
                    else:
                        assert r.bounds == (-m*radius, d*radius)
                        assert r.bounds[0] <= gap <= r.bounds[1]
    assert comparisons == 378


def test_order_can_hide_a_refusal():
    a, b = two_marks(1), two_marks(2)
    x = product_term()
    p = compile_word(x, level=1)
    assert grid(p, 1, a.yes, b.yes).bounds == (-4, 2)
    assert grid(p, 2, a.yes, b.yes).witness == Bit(0, Q(-1, 2), True)
    assert grid(p, 2, b.yes, a.yes).bounds == (-2, 1)
    assert grid(p, 4, b.yes, a.yes).witness == Bit(1, Q(-3, 4), True)
    r = adaptive(p, 2, a.yes, b.yes)
    assert tuple(r.source[:4]) == (Bit(0, Q(-1, 2), True), Bit(0, Q(-1, 4), False),
                                  Bit(1, Q(-1, 2), False), Bit(1, Q(-3, 4), False))
    assert len(r.source) == 12 and len(r.target) == 3
    assert r.witness == Bit(0, Q(-1, 2), True)
    r = grid(compile_word(x, (1, 0), level=1), 2, a.yes, b.yes)
    assert r.source == r.target and len(r.source) == 30
    r = adaptive(compile_word(joined(), level=1), 2, a.yes, b.yes)
    assert (len(r.source), len(r.target)) == (4, 1)


def test_brackets_by_closed_form_rather_than_bisection():
    cases = 0
    u = unit(1)
    for lo, hi in [(-2, 1), (0, 0), (Q(-5, 3), Q(-1, 3)), (-1, 0)]:
        for b in range(8):
            for z in range(73):
                h = lo+Q(z, 72)*(hi-lo)
                log = bisect(u, lambda _, q: q < h, lo, hi, b)
                yes = [q for q, flag in log if flag]
                j = max(ceil(Q(z*2**b, 72))-1, 0)
                assert (yes[-1] if yes else lo) == lo+Q(j, 2**b)*(hi-lo)
                assert len(log) == b
                assert all(lo <= q <= hi and (q < h) == flag for q, flag in log)
                cases += 1
    assert cases == 2336


def test_adaptive_uses_the_entry_once():
    p = Plan((unit(1),)*2, (unit(1),)*3, 1)
    a, b = [], []

    def first(x, q):
        a.append((x, q))
        return q < Q(-1, 8)

    def second(x, q):
        b.append((x, q))
        return True  # the target can lie above the top of A's interval

    assert adaptive(p, 0, first, second).bounds == (-3, 2)
    assert not a and not b
    r = adaptive(p, 4, first, second)
    assert r.bounds == (Q(-3, 16), Q(1, 8))
    assert len(a) == len(r.source) == 20 and len(b) == len(r.target) == 5
    assert {q for _, q in b} == {Q(-3, 16)}
    assert b == [(p.words[z.index], z.q) for z in r.target]


def test_zero_coordinates_endpoints_and_variation():
    def unused(*_):
        raise AssertionError("empty schedule requested a bit")
    for p in [compile_word(unit(0)), compile_word(unit(0), level=1)]:
        assert adaptive(p, 4, unused, unused).bounds == (0, 0)
        assert grid(p, 3, unused, unused).bounds == (0, 0)
    p = compile_word(unit(1))
    no = lambda u, q: False
    assert len(grid(p, 2, no, no).source) == 1
    assert adaptive(p, 3, no, unused).bounds == (0, 0)
    assert interval_reply(-1, -1, -1) is False
    assert interval_reply(-1, 0, -1) is None
    assert interval_reply(-1, 0, -2) is True
    assert interval_reply(-1, 0, 0) is False
    assert interval_reply("-1/2", "-1/3", "-2/5") is None
    with pytest.raises(ValueError):
        interval_reply(1, -1, 0)
    with pytest.raises(ValueError):
        adaptive(p, 1, lambda *_: None, no)
    with pytest.raises(ValueError):
        bisect(unit(1), no, 1, -1, 3)


def test_constant_total_is_required():
    # A bottom name and B top. Forward yes transfer alone allows a strict gain.
    x = seed(1, Form("name", 1, "X"))
    p = compile_word(x, level=1)
    a, b = (CountingModel(2, 1, 1, {"X": ids}) for ids in ([], [0]))
    assert a.height(x) == -1 and b.height(x) == 0
    assert grid(p, 8, a.yes, b.yes).witness is None
    with pytest.raises(ValueError, match="equal named lengths"):
        inspect_lists(x, a, b)


def test_fixed_level_integer_maps():
    for p, n in ((2, 0), (2, 1), (3, 1), (5, 1), (2, 2), (3, 2)):
        model = CountingModel(p, n, 1, {"X": [0]})
        m = p**n
        for i, j in product(range(-2, 3), repeat=2):
            t = Matrix(2, [[i, j]])
            x, y = unit(2), move(n, unit(1))
            a, b = add(t, x, y), cut(t, x, y)
            pairs = list(product(range(m), repeat=2))
            assert model.run(a) == {( (i*u+j*v) % m,) for u, v in pairs}
            assert model.run(b) == {(u, v) for u, v in pairs if (i*u+j*v) % m == 0}
            assert model.height(a)+model.height(b) == -n
            assert model.run(a) == model.run(add(Matrix(2, [[i+m, j-m]]), x, y))
            inspect_lists(b, model, model, (1, 0))
