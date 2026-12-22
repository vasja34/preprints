"""Finite-word compiler. This module has no access to either geometry.

An expression is a tree, with shared immutable children. A matrix has explicit
dimensions, including at arity zero. The entry (r,c) sends input c to output r.
A name is an uninterpreted token for a path/cut pair in the common signature.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil
from typing import Iterable, Iterator


def rational(v: int | str | Q) -> Q:
    if type(v) not in (int, str, Q):
        raise ValueError("use exact rational inputs")
    try:
        return Q(v)
    except ZeroDivisionError as exc:
        raise ValueError("invalid rational with denominator zero") from exc


def natural(x: int) -> int:
    if type(x) is not int or x < 0:
        raise ValueError("expected a nonnegative integer")
    return x


@dataclass(frozen=True, slots=True)
class Matrix:
    cols: int
    rows: tuple[tuple[Q, ...], ...]

    def __init__(self, cols: int, rows: Iterable[Iterable[int | str | Q]]):
        object.__setattr__(self, "cols", natural(cols))
        data = tuple(tuple(map(rational, row)) for row in rows)
        if any(len(r) != cols for r in data):
            raise ValueError("wrong row width")
        object.__setattr__(self, "rows", data)

    @property
    def shape(self) -> tuple[int, int]:
        return len(self.rows), self.cols


def identity(d: int) -> Matrix:
    return Matrix(natural(d), ([int(i == j) for j in range(d)] for i in range(d)))


def match(condition: bool) -> None:
    if not condition:
        raise ValueError("ill-typed inputs or incorrect matrix shape")


@dataclass(frozen=True, slots=True)
class Form:
    op: str
    d: int
    name: str = ""
    matrix: Matrix | None = None
    args: tuple[Form, ...] = ()

    def __post_init__(self):
        natural(self.d)
        match(type(self.args) is tuple and all(isinstance(v, Form) for v in self.args))
        match(type(self.name) is str and (self.op == "name") == bool(self.name))
        match((self.op in ("map", "pre")) == (self.matrix is not None))
        if self.op == "name":
            match(self.d == 1 and not self.args)
        elif self.op == "zero":
            match(not self.args)
        elif self.op in ("sup", "inf"):
            match(len(self.args) == 2 and all(x.d == self.d for x in self.args))
        elif self.op in ("map", "pre"):
            match(len(self.args) == 1 and isinstance(self.matrix, Matrix))
            pair = (self.d, self.args[0].d)
            match(self.matrix.shape == (pair if self.op == "map" else pair[::-1]))
        else:
            raise ValueError(f"unknown rational operation {self.op}")

    def pair(self) -> Form:
        if self.op in ("zero", "name"):
            raise ValueError("a leaf has no complementary operation")
        if self.op in ("sup", "inf"):
            return Form("inf" if self.op == "sup" else "sup", self.d, args=self.args)
        x, = self.args
        if self.op == "map":
            ker = Form("pre", x.d, matrix=self.matrix, args=(Form("zero", self.d),))
            return Form("inf", x.d, args=(x, ker))
        # The full space is the inverse image of zero by the zero endomorphism.
        zero = Matrix(self.d, ([0]*self.d for _ in range(self.d)))
        full = Form("pre", self.d, matrix=zero, args=(Form("zero", self.d),))
        space = Form("map", x.d, matrix=self.matrix, args=(full,))
        return Form("sup", x.d, args=(space, x))


@dataclass(frozen=True, slots=True)
class Word:
    op: str
    d: int
    args: tuple[Word, ...] = ()
    matrix: Matrix | None = None
    amount: Q = Q(0)
    form: Form | None = None

    def __post_init__(self):
        natural(self.d)
        object.__setattr__(self, "amount", rational(self.amount))
        match(type(self.args) is tuple and all(isinstance(v, Word) for v in self.args))
        match((self.op == "seed") == (self.form is not None))
        match((self.op in ("add", "cut")) == (self.matrix is not None))
        match(self.op in ("seed", "move") or self.amount == 0)
        if self.op == "base":
            match(not self.args)
        elif self.op == "seed":
            match(not self.args and isinstance(self.form, Form) and self.form.d == self.d)
            match(self.amount.denominator == 1 and self.amount >= 0)
        elif self.op == "move":
            match(len(self.args) == 1 and self.args[0].d == self.d)
        elif self.op in ("add", "cut"):
            match(isinstance(self.matrix, Matrix) and len(self.args) == 2)
            x, y = self.args
            match(self.matrix.shape == (y.d, x.d))
            match(all(e.denominator == 1 for r in self.matrix.rows for e in r))
            match(self.d == (x.d if self.op == "cut" else y.d))
        else:
            raise ValueError(f"unknown local operation {self.op}")

    def width(self) -> Q:
        if self.op == "base":
            return Q(0)
        if self.op == "seed":
            return self.amount
        if self.op == "move":
            return self.args[0].width() + abs(self.amount)
        return max(u.width() for u in self.args)

    def common(self, n: int) -> bool:
        """Fixed quotient grammar. Only the floor uses a shift."""
        natural(n)
        if self.op == "base":
            return True
        if self.op == "seed":
            return self.form.op == "name" and self.amount == n
        if self.op == "move":
            return self.amount == n and self.args[0].op == "base"
        return all(u.common(n) for u in self.args)


def unit(d: int) -> Word:
    return Word("base", d)


def seed(n: int, f: Form) -> Word:
    return Word("seed", f.d, amount=Q(natural(n)), form=f)


def move(q: int | str | Q, x: Word) -> Word:
    return Word("move", x.d, args=(x,), amount=rational(q))


def add(t: Matrix, x: Word, y: Word) -> Word:
    return Word("add", y.d, (x, y), t)


def cut(t: Matrix, x: Word, y: Word) -> Word:
    return Word("cut", x.d, (x, y), t)


def peel(x: Word, order: tuple[int, ...] | None = None, *, level: int | None = None) -> list[Word]:
    """Project the last coordinate, then recurse on its zero fibre.

    At a fixed level use the floor for a projection and the unit for a pullback.
    For the unrestricted grammar use the two edges of the enclosing strip.
    """
    if level is not None and not x.common(level):
        raise ValueError("expression leaves the requested level")
    if order is None:
        order = tuple(range(x.d))
    if any(type(i) is not int for i in order) or sorted(order) != list(range(x.d)):
        raise ValueError("give a permutation of the output coordinates")
    answer = []
    bound = x.width() if level is None else Q(level)
    while x.d:
        last = order[-1]
        projection = Matrix(x.d, [[int(j == last) for j in range(x.d)]])
        insertion = Matrix(x.d-1, ([int(j == i) for j in order[:-1]] for i in range(x.d)))
        answer.append(add(projection, x, move(bound, unit(1))))
        box = unit(x.d-1)
        x = cut(insertion, move(-bound, box) if level is None else box, x)
        order = tuple(range(x.d))
    return answer


def seed_partners(n: int, e: Form) -> Iterator[Word]:
    if e.args:
        yield from peel(seed(n, e.pair()))
        for u in e.args:
            yield from seed_partners(n, u)


def partners(x: Word, level: int | None) -> Iterator[Word]:
    """Visit the input children only. Never recurse on the emitted complement."""
    if x.op == "seed":
        yield from seed_partners(int(x.amount), x.form)
    elif x.op in ("add", "cut"):
        pair = cut if x.op == "add" else add
        yield from peel(pair(x.matrix, *x.args), level=level)
    for u in x.args:
        yield from partners(u, level)


@dataclass(frozen=True, slots=True)
class Plan:
    front: tuple[Word, ...]
    back: tuple[Word, ...]
    level: int | None = None

    def __post_init__(self):
        if self.level is not None:
            natural(self.level)
        for u in self.words:
            if u.d != 1 or (self.level is not None and not u.common(self.level)):
                raise ValueError("expected unary queries within the selected language")

    @property
    def words(self) -> tuple[Word, ...]:
        return self.front + self.back

    @property
    def radius(self) -> int:
        return max((ceil(u.width()) for u in self.words), default=0)

    @property
    def bracket(self) -> tuple[Q, Q]:
        if self.level is not None:
            return Q(-self.level), Q(0)
        return Q(-self.radius), Q(self.radius)

    def grid(self, k: int) -> Iterator[tuple[int, Word, Q]]:
        if not natural(k):
            raise ValueError("a positive mesh denominator is required")
        z = self.radius * k
        for i, u in enumerate(self.words):
            for j in range(-z, z+1):
                yield i, u, Q(j, k)

    def encode(self) -> dict:
        return {"level": self.level, "N": self.radius,
                "F": [encode(x) for x in self.front], "G": [encode(x) for x in self.back]}


def compile_word(x: Word, order: tuple[int, ...] | None = None, *, level: int | None = None) -> Plan:
    return Plan(tuple(peel(x, order, level=level)), tuple(partners(x, level)), level)


def encode(x: Form | Word) -> dict:
    """Unfold sharing for interchange. Use rational strings, never binary floats."""
    data = {"op": x.op, "d": x.d}
    if x.args:
        data["args"] = [encode(a) for a in x.args]
    if x.matrix is not None:
        data["matrix"] = {"cols": x.matrix.cols, "rows": [[str(v) for v in row] for row in x.matrix.rows]}
    if isinstance(x, Form):
        if x.name:
            data["name"] = x.name
    else:
        if x.op in ("move", "seed"):
            data["amount"] = str(x.amount)
        if x.form is not None:
            data["form"] = encode(x.form)
    return data


def decode(data: dict, kind: type = Word) -> Form | Word:
    """Decode a JSON-compatible tree, validating dimensions at every node."""
    if not isinstance(data, dict) or kind not in (Word, Form):
        raise ValueError("expected a word or form object")
    d = dict(data)
    if not isinstance(d.get("op"), str) or "d" not in d:
        raise ValueError("each node needs an operation and an arity")
    op = d["op"]
    fields = {"op", "d"}
    if op in ("move", "add", "cut", "map", "pre", "sup", "inf"):
        fields.add("args")
    if op in ("add", "cut", "map", "pre"):
        fields.add("matrix")
    if op in ("seed", "move"):
        fields.add("amount")
    if op == "seed":
        fields.add("form")
    if op == "name":
        fields.add("name")
    if set(d) != fields or ("args" in d and not isinstance(d["args"], list)):
        raise ValueError("missing or extra fields, or invalid argument array for "+op)
    if "matrix" in d:
        m = d["matrix"]
        if (not isinstance(m, dict) or set(m) != {"cols", "rows"}
            or not isinstance(m["rows"], list) or not all(isinstance(r, list) for r in m["rows"])):
            raise ValueError("use a matrix object with cols and an array of row arrays")
        d["matrix"] = Matrix(**m)
    if "form" in d:
        d["form"] = decode(d["form"], Form)
    if "args" in d:
        d["args"] = tuple(decode(a, kind) for a in d["args"])
    return kind(**d)
