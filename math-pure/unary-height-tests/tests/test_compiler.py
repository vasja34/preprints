"""Check the syntax before consulting a finite evaluator."""
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src/python"))
from compiler import (Form, Matrix, Plan, Word, add, compile_word, cut, decode,
                      encode, identity, move, peel, seed, unit)
from demo import read_word
from dictionary import to_formula, to_word
from finite_model import CountingModel, inspect_lists, joined, product_term, two_marks


@pytest.mark.parametrize("filename,d,m,N,positions", [
    ("empty", 0, 0, 0, 0), ("zero-target", 0, 1, 2, 9),
    ("mixed", 1, 4, 3, 65), ("pair", 2, 4, 1, 30), ("sum", 1, 1, 1, 10),
])
def test_examples(filename, d, m, N, positions):
    word = read_word(ROOT/"tests/examples"/(filename+".json"))
    assert decode(encode(word)) == word
    plan = compile_word(word)
    assert (len(plan.front), len(plan.back), plan.radius) == (d, m, N)
    assert len(list(plan.grid(2))) == positions
    for entry in plan.words:
        assert entry.d == 1
        assert entry.width() <= word.width()
        assert decode(encode(entry)) == entry


def test_permutations():
    x = move("-2/3", move(1, unit(4)))
    for order in permutations(range(4)):
        row = peel(x, order)
        assert len(row) == 4 and all(u.width() == Q(5, 3) for u in row)
        assert row[0].matrix.rows == (tuple(int(i == order[-1]) for i in range(4)),)
        rest = row[1].args[0]
        assert rest.matrix.rows == tuple(tuple(int(j == i) for j in order[:-1]) for i in range(4))
        assert rest.args == (move("-5/3", unit(3)), x)
        assert row[0].args[1] == move("5/3", unit(1))
        assert row[1].matrix.rows == ((0, 0, 1),)


def test_rational_complements():
    e = read_word(ROOT/"tests/examples/mixed.json")
    meet = e.args[0].form
    x, image = meet.args
    pull, = image.args
    assert meet.pair() == Form("sup", 1, args=(x, image))
    assert meet.pair().pair() == meet
    zero = Form("zero", 1)
    ker = Form("pre", 2, matrix=image.matrix, args=(zero,))
    assert image.pair() == Form("inf", 2, args=(pull, ker))
    full = Form("pre", 2, matrix=Matrix(2, [[0, 0], [0, 0]]), args=(Form("zero", 2),))
    assert pull.pair() == Form("sup", 1, args=(Form("map", 1, matrix=pull.matrix,
                                                    args=(full,)), pull.args[0]))
    assert compile_word(e).back == tuple(q for f in (meet, image, pull)
                                          for q in peel(seed(2, f.pair())))
    assert all(u.width() == 2 for u in compile_word(e).back)
    with pytest.raises(ValueError):
        to_word(2, meet)  # a rational coefficient on the quotient
    with pytest.raises(ValueError):
        to_formula(2, e)


def test_partners_recurse_into_original_children_only():
    a, b = joined().args
    alt = cut(identity(1), a, b)
    x = add(identity(1), joined(), joined())
    plan = compile_word(x, level=1)
    assert plan.back == tuple(peel(cut(identity(1), joined(), joined()), level=1)
                              + peel(alt, level=1)*2)
    assert all(u.common(1) for u in plan.words)
    assert plan.bracket == (-1, 0)
    assert compile_word(x).bracket == (-1, 1)
    assert compile_word(unit(2)).radius == 0
    assert compile_word(unit(2), level=3).radius == 3


def test_dictionary_nontrivial_formula_and_roundtrip():
    u, v = (Form("name", 1, label) for label in ("U", "V"))
    left = Form("pre", 2, matrix=Matrix(2, [[1, 0]]), args=(u,))
    right = Form("pre", 2, matrix=Matrix(2, [[-1, 1]]), args=(v,))
    both = Form("inf", 2, args=(left, right))
    out = Form("map", 1, matrix=Matrix(2, [[0, 1]]), args=(both,))
    for n in (0, 1, 2):
        model = CountingModel(2, n, 2, {"U": [0], "V": [1]})
        y = to_word(n, both)
        assert model.run(y) == frozenset((i, 0, i, j) for i in range(2**n) for j in range(2**n))
        assert model.run(to_word(n, out)) == model.box(1)
        for x in (y, to_word(n, out), unit(0), move(n, unit(2)),
                  to_word(n, Form("sup", 1, args=(u, v)))):
            f = to_formula(n, x)
            assert decode(encode(f), Form) == f
            assert model.run(to_word(n, f)) == model.run(x)
            assert x.common(n)
            assert all(item.common(n) for item in compile_word(x, level=n).words)


@pytest.mark.parametrize("invalid", [
    lambda: unit(True), lambda: unit(-1), lambda: identity(-1),
    lambda: seed(-1, Form("zero", 1)), lambda: move(0.1, unit(1)),
    lambda: Form("zero", 1).pair(), lambda: Form("name", 2, "U"),
    lambda: Form("name", 1, ""), lambda: Form("unknown", 1),
    lambda: Form("map", 2, matrix=identity(1), args=(Form("zero", 1),)),
    lambda: Word("cut", 1, (unit(1), unit(2)), identity(1)),
    lambda: add(Matrix(1, [["1/3"]]), unit(1), unit(1)),
    lambda: Matrix(2, [[0]]), lambda: peel(unit(3), (0, 1, 1)),
    lambda: compile_word(unit(1), (False,)), lambda: Plan((unit(0),), ()),
    lambda: compile_word(move(1, unit(2)), level=2),
    lambda: compile_word(seed(1, Form("zero", 1)), level=1),
    lambda: next(compile_word(unit(0)).grid(0)), lambda: decode([]),
    lambda: decode({"op": "move", "d": 2, "args": [{"op": "base", "d": 1}]}),
    lambda: decode({"op": "seed", "d": 1, "amount": "1/2", "form": {"op": "zero", "d": 1}}),
    lambda: to_formula(1, move(-1, unit(1))),
    lambda: CountingModel(4, 1, 1, {}), lambda: CountingModel(2, 1, 1, {"X": [2]}),
    lambda: two_marks(3), lambda: two_marks(1).box(5),
    lambda: two_marks(1).run(seed(1, Form("name", 1, "W"))),
    lambda: two_marks(1).run(move(-1, unit(1))),
    lambda: two_marks(1).yes(unit(2), Q(0)),
    lambda: inspect_lists(joined(), two_marks(0), CountingModel(2, 1, 4, {"U": [], "V": [0]})),
    lambda: inspect_lists(product_term(), two_marks(0), CountingModel(2, 2, 4, {})),
])
def test_refuse_inconsistent_data(invalid):
    with pytest.raises(ValueError):
        invalid()
