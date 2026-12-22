"""Small quotient exercises with explicit tuples over Z/(p^n).

The objects are finite counting models. They are not the full geometries in
the reconstruction theorem. The compiler receives no model or point set.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import product
from typing import Iterable

from compiler import Form, Matrix, Word, add, compile_word, cut, identity, move, natural, seed, unit

Point = tuple[int, ...]  # a tuple of rows, flattened in row-major order
Space = frozenset[Point]


class CountingModel:
    """One row is r copies of Z/(p^n), with weight log_p(cardinality)/r."""
    def __init__(self, p: int, n: int, r: int, names: dict[str, Iterable[int]]):
        if type(p) is not int or p not in (2, 3, 5, 7):
            raise ValueError("choose p from 2, 3, 5, 7")
        if natural(n) > 8 or not 1 <= natural(r) <= 12:
            raise ValueError("use 0 to 8 layers and 1 to 12 entries")
        self.p, self.n, self.r = p, n, r
        self.m = p**n
        self.names = {a: frozenset(ids) for a, ids in names.items()}
        for name, ids in self.names.items():
            if type(name) is not str or not name or any(type(i) is not int or not 0 <= i < r for i in ids):
                raise ValueError("use named coordinate subgroups")
        self._values: dict[Word, Space] = {}

    def box(self, d: int) -> Space:
        natural(d)
        if self.m > 1 and (d*self.r > 16 or self.m**(d*self.r) > 65536):
            raise ValueError("finite exercise exceeds the enumeration limit")
        if d > 200:
            raise ValueError("too many coordinates for this finite exercise")
        return frozenset(product(range(self.m), repeat=self.r*d))

    def linear(self, t: Matrix, v: Point) -> Point:
        return tuple(sum(int(a)*v[j*self.r+k] for j, a in enumerate(row)) % self.m
                     for row in t.rows for k in range(self.r))

    def run(self, x: Word) -> Space:
        if x not in self._values:
            if not x.common(self.n):
                raise ValueError("this evaluator supports only one fixed quotient level")
            self._values[x] = self._eval(x)
        return self._values[x]

    def _eval(self, x: Word) -> Space:
        if x.op == "base":
            return self.box(x.d)
        if x.op == "move":
            # At a fixed level the only internal shift produces the zero subgroup.
            if x.d > 200:
                raise ValueError("too many coordinates for this finite exercise")
            return frozenset({(0,)*(self.r*x.d)})
        if x.op == "seed":
            active = self.names.get(x.form.name)
            if active is None:
                raise ValueError("missing name "+x.form.name)
            return frozenset(v for v in self.box(1)
                             if all(i in active or z == 0 for i, z in enumerate(v)))
        left, right = map(self.run, x.args)
        if x.op == "cut":
            return frozenset(u for u in left if self.linear(x.matrix, u) in right)
        if len(left)*len(right) > 1_048_576:
            raise ValueError("sum exceeds the enumeration limit")
        return frozenset(tuple((a+b) % self.m for a, b in zip(v, y, strict=True))
                         for v in {self.linear(x.matrix, u) for u in left} for y in right)

    def height(self, x: Word) -> Q:
        size, power = len(self.run(x)), 0
        if not size:
            raise ArithmeticError("a subgroup contains zero")
        while size > 1:
            size, rem = divmod(size, self.p)
            if rem:
                raise ArithmeticError("expected a prime-power cardinality")
            power += 1
        return Q(power, self.r) - self.n*x.d

    def yes(self, u: Word, q: Q) -> bool:
        if u.d != 1:
            raise ValueError("only one-coordinate questions are permitted")
        return q < self.height(u)


def two_marks(overlap: int) -> CountingModel:
    if natural(overlap) > 2:
        raise ValueError("the overlap is 0, 1 or 2")
    return CountingModel(2, 1, 4, {"U": (0, 1), "V": (2-overlap, 3-overlap)})


def joined() -> Word:
    return add(identity(1), seed(1, Form("name", 1, "U")), seed(1, Form("name", 1, "V")))


def product_term() -> Word:
    """The two coordinates lie in U and V. Change coordinates to (x,x+y)."""
    x, y = joined().args
    first = cut(Matrix(2, [[1, 0]]), unit(2), x)
    pair = cut(Matrix(2, [[0, 1]]), first, y)
    return add(Matrix(2, [[1, 0], [1, 1]]), pair, move(1, unit(2)))


def inspect_lists(x: Word, a: CountingModel, b: CountingModel, order=None):
    if (a.p, a.n) != (b.p, b.n) or set(a.names) != set(b.names):
        raise ValueError("use the same place, level and signature")
    if a.n and any(Q(len(a.names[k]), a.r) != Q(len(b.names[k]), b.r) for k in a.names):
        raise ValueError("the comparison requires equal named lengths")
    plan = compile_word(x, order, level=a.n)
    total = []
    for model in a, b:
        value = model.height(x)
        front = sum(map(model.height, plan.front), Q(0))
        if value != front:
            raise ArithmeticError(f"the flag total {front} differs from {value}")
        total.append(front + sum(map(model.height, plan.back), Q(0)))
    if total[0] != total[1]:
        raise ArithmeticError("the paired totals differ")
    return plan
