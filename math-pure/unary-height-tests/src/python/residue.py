"""Independent exact evaluation of a last-coordinate question on small examples.

Each name selects some of r independent copies of Q. Take the rational
subspace, intersect with the p-integral vectors, then reduce the last
coordinate. No compiler internals, input word or counting evaluator are used.
"""
from __future__ import annotations

from fractions import Fraction as Q
from functools import lru_cache
from typing import Iterable

from compiler import Form, identity, natural
from diagrams import valuation

Vector = tuple[Q, ...]
Basis = tuple[Vector, ...]


def pivots(p: int, rows: Iterable[Vector]) -> tuple[tuple[int, ...], Basis]:
    """Reduce by a pivot of least valuation, clearing its column in every row.

    The resulting rows are p-integral with identity pivot columns. Hence a
    linear combination is p-integral exactly when every coefficient is.
    """
    a = [list(r) for r in rows if any(r)]
    ids = []
    for i in range(len(a)):
        best = None
        for j in range(i, len(a)):
            for k, z in enumerate(a[j]):
                if z:
                    v = valuation(p, z.numerator) - valuation(p, z.denominator)
                    if best is None or v < best[0]:
                        best = v, j, k
        if best is None:
            break
        _, j, k = best
        ids.append(k)
        a[i], a[j] = a[j], a[i]
        pivot = a[i][k]
        if pivot != 1:
            a[i] = [v/pivot for v in a[i]]
        nonzero = [(h, z) for h, z in enumerate(a[i]) if z]
        for j, r in enumerate(a):
            c = r[k]
            if c and j != i:
                for h, z in nonzero:
                    r[h] -= c*z
    return tuple(ids), tuple(tuple(v) for v in a[:len(ids)])


def kernel(p: int, d: int, equations: Iterable[Vector]) -> Basis:
    """One rational solution for each free variable."""
    ids, a = pivots(p, equations)
    out = []
    for j in range(d):
        if j not in ids:
            x = [Q(0)]*d
            x[j] = Q(1)
            for k, r in zip(ids, a, strict=True):
                x[k] = -r[j]
            out.append(tuple(x))
    return tuple(out)


def dot(v: Vector, w: Vector) -> Q:
    return sum((a*b for a, b in zip(v, w, strict=True) if a and b), Q(0))


@lru_cache(maxsize=2048)
def space(e: Form, p: int, active: frozenset[str]) -> Basis:
    if e.op == "zero":
        return ()
    if e.op == "name":
        return identity(1).rows if e.name in active else ()
    a = space(e.args[0], p, active)
    if e.op == "map":
        return pivots(p, (tuple(dot(row, x) for row in e.matrix.rows) for x in a))[1]
    if e.op == "pre":
        orthogonal = kernel(p, len(e.matrix.rows), a)
        transpose = tuple(zip(*e.matrix.rows)) if e.matrix.rows else ((),)*e.d
        return kernel(p, e.d, (tuple(dot(row, x) for row in transpose) for x in orthogonal))
    b = space(e.args[1], p, active)
    if e.op == "sup":
        return pivots(p, a+b)[1]
    return kernel(p, e.d, kernel(p, e.d, a) + kernel(p, e.d, b))


def names(e: Form):
    if e.op == "name":
        yield e.name
    for child in e.args:
        yield from names(child)


class ResidueReader:
    def __init__(self, p: int, r: int, marks: dict[str, Iterable[int]]):
        valuation(p, 1)
        if not natural(r):
            raise ValueError("at least one channel is needed")
        data = {k: frozenset(v) for k, v in marks.items()}
        for key, ids in data.items():
            if not isinstance(key, str) or not key or any(natural(i) >= r for i in ids):
                raise ValueError("invalid coordinate assignment")
        self.p, self.r, self.marks = p, r, frozenset(data)
        self.signature = p, frozenset((k, Q(len(ids),r)) for k, ids in data.items())
        self.supports = tuple(frozenset(k for k, ids in data.items() if j in ids) for j in range(r))

    def read(self, e: Form) -> Q:
        if e.d == 0:
            raise ValueError("the last coordinate must exist")
        if not self.marks.issuperset(names(e)):
            raise ValueError("missing name in residue reader")
        hits = 0
        for s in self.supports:
            _, a = pivots(self.p, space(e, self.p, s))
            if any(v.denominator % self.p == 0 for row in a for v in row):
                raise ArithmeticError("nonintegral reduced basis")
            hits += any(v[-1].numerator % self.p for v in a)
        return Q(hits, self.r)

    def yes(self, e: Form, t: Q) -> bool:
        return t < self.read(e)
