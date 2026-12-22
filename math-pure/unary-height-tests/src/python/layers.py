"""Compile integer-displacement words into last-coordinate residue questions.

All constructors in this module are independent of the observed system.
Matrix rows are output coordinates. Lists retain zero rows and repetitions.
For numerical exercises see residue.py, which has no access to the input word.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import chain
from typing import Iterator, Protocol

from compiler import Form, Matrix, Word, add, compile_word, identity, match, move, natural, seed, unit
from diagrams import valuation


def scalar(d: int, a: int) -> Matrix:
    return Matrix(d, ([a * x for x in row] for row in identity(d).rows))


def columns(a: Matrix, b: Matrix) -> Matrix:
    return Matrix(a.cols + b.cols, (r+s for r, s in zip(a.rows, b.rows, strict=True)))


def multiply(t: Matrix, a: Matrix) -> Matrix:
    match(t.cols == len(a.rows))
    return Matrix(a.cols, ([sum(c*r[k] for c, r in zip(row, a.rows, strict=True) if c)
                            for k in range(a.cols)] for row in t.rows))


def select(d: int, indices) -> Matrix:
    return Matrix(d, ([int(k == j) for k in range(d)] for j in indices))


def full(d: int) -> Form:
    return Form("pre", d, matrix=scalar(d, 0), args=(Form("zero", d),))


def pair(e: Form, f: Form) -> Form:
    d = e.d + f.d
    left = Form("pre", d, matrix=select(d, range(e.d)), args=(e,))
    right = Form("pre", d, matrix=select(d, range(e.d, d)), args=(f,))
    return Form("inf", d, args=(left, right))


def relation(e: Form, f: Form, a: Matrix, b: Matrix) -> Form:
    """Rational equation a u + b v = 0 on the product E × F."""
    match((a.cols, b.cols) == (e.d, f.d))
    d = e.d + f.d
    kernel = Form("pre", d, matrix=columns(a, b), args=(Form("zero", len(a.rows)),))
    return Form("inf", d, args=(pair(e, f), kernel))


@dataclass(frozen=True)
class Presentation:
    out: Matrix
    term: Form

    def __post_init__(self):
        match(self.out.cols == self.term.d)
        match(all(c.denominator == 1 for row in self.out.rows for c in row))

    def divide(self, p: int) -> Presentation:
        """Introduce the integral output y with a u + p y = 0."""
        d, n = self.out.shape
        return Presentation(select(n+d, range(n, n+d)),
                            relation(self.term, full(d), self.out, scalar(d, p)))

    def rows(self, p: int, order=None) -> Iterator[Form]:
        """Probe each residue row, forcing all earlier rows to vanish modulo p."""
        a, e = self.out, self.term
        d = len(a.rows)
        if order is None:
            order = tuple(range(d))
        if any(type(i) is not int for i in order) or sorted(order) != list(range(d)):
            raise ValueError("give a permutation of output coordinates")
        for position in range(d-1, -1, -1):
            h = order[position]
            t = Matrix(a.cols, [a.rows[h]])
            graph = Matrix(a.cols, identity(a.cols).rows + t.rows)
            yield Form("map", a.cols+1, matrix=graph, args=(e,))
            if position:
                e = relation(full(1), e, scalar(1, p), t)
                a = Matrix(a.cols+1, ((0,)+r for r in a.rows))


def radius(x: Word, w: int | None) -> int:
    if w is None:
        w = int(x.width())
    if any(u.amount.denominator != 1 for u in walk(x)):
        raise ValueError("every internal displacement must be an integer")
    if natural(w) < x.width():
        raise ValueError("radius below the syntactic width")
    return w


def walk(x: Word) -> Iterator[Word]:
    yield x
    for y in x.args:
        yield from walk(y)


def normal(x: Word, p: int, w: int | None = None) -> Presentation:
    """Return (a,E) representing p^w times the word, including negative moves."""
    valuation(p, 1)
    return _normal(x, p, radius(x, w))


def _normal(x: Word, p: int, w: int) -> Presentation:
    d = x.d
    if x.op == "base":
        return Presentation(scalar(d, p**w), full(d))
    if x.op == "seed":
        return Presentation(columns(scalar(d, p**w), scalar(d, p**(w+int(x.amount)))),
                            pair(x.form, full(d)))
    if x.op == "move":
        return _normal(x.args[0], p, w + int(x.amount))
    u, v = (_normal(z, p, w) for z in x.args)
    ta = multiply(x.matrix, u.out)
    if x.op == "add":
        return Presentation(columns(ta, v.out), pair(u.term, v.term))
    projected = columns(Matrix(v.term.d, ([0]*v.term.d for _ in range(d))), u.out)
    return Presentation(projected, relation(v.term, u.term, v.out, ta))


def layers(x: Word, p: int, w: int | None = None, order=None) -> Iterator[tuple[Form, ...]]:
    """Yield one row flag per layer, including the empty flag if d = 0."""
    w = radius(x, w)
    u = normal(x, p, w)
    for h in range(2*w):
        yield tuple(u.rows(p, order))
        if h+1 < 2*w:
            u = u.divide(p)


def query(e: Form, r: Q) -> Word:
    if not e.d:
        raise ValueError("a probe needs a last coordinate")
    last = select(e.d, [e.d-1])
    return move(r-1, add(last, seed(1, e), move(1, unit(1))))


@dataclass(frozen=True)
class ResiduePlan:
    p: int
    w: int
    d: int
    m: int
    probes: tuple[Form, ...]

    def __post_init__(self):
        valuation(self.p, 1)
        match(len(self.probes) == (natural(self.d)+natural(self.m))*2*natural(self.w))
        match(all(v.d >= 1 for v in self.probes))

    def schedule(self, k: int) -> Iterator[tuple[int, Form, Q]]:
        if not natural(k):
            raise ValueError("mesh denominator must be positive")
        for i, q in enumerate(self.probes):
            for j in range(k+1):
                yield i, q, Q(j, k)

    def bounds(self, k: int) -> tuple[Q, Q]:
        if not natural(k):
            raise ValueError("mesh denominator must be positive")
        return Q(-2*self.w*self.m, k), Q(2*self.w*self.d, k)


def plan(x: Word, p: int, w: int | None = None, order=None) -> ResiduePlan:
    """Ordinary flags first, then exactly 2w probes for each unary occurrence."""
    valuation(p, 1)
    w = radius(x, w)
    batch = compile_word(x, order)
    probes = tuple(q for u in batch.words for q in chain.from_iterable(layers(u, p, w)))
    return ResiduePlan(p, w, x.d, len(batch.back), probes)


class Replies(Protocol):
    """The prime and calibration are public parameters shared by both systems."""
    signature: tuple[int, frozenset[tuple[str, Q]]]

    def yes(self, e: Form, t: Q) -> bool: ...


def compare(s: ResiduePlan, k: int, source: Replies, target: Replies) -> dict:
    """Require a common public signature and honest strict bits at the plan's prime.

    The signature checks the declared place and named marginal masses only.
    Arbitrary bit providers must themselves satisfy the promised arithmetic laws.
    """
    if not all(hasattr(c, "signature") and callable(getattr(c, "yes", None))
               for c in (source, target)):
        raise ValueError("use two signed bit providers with a public signature")
    if source.signature != target.signature or source.signature[0] != s.p:
        raise ValueError("the plan and both readers need the same prime and calibration")
    replies = []
    rejected = None
    for i, q, r in s.schedule(k):
        a, b = source.yes(q, r), target.yes(q, r)
        if type(a) is not bool or type(b) is not bool:
            raise ValueError("both oracles must return exact yes or no answers")
        replies.append((i, r, a, b))
        if rejected is None and a and not b:
            rejected = (i, r)
    return {"trace": replies, "rejected": rejected,
            "bounds": s.bounds(k) if rejected is None else None}
