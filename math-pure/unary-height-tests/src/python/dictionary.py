"""The two translations at a fixed quotient level, in the common signature.

A quotient formula is a Form with *integer* matrices, read in the quotient,
not a rational form evaluated before specialization. Name tokens stay fixed.
"""
from compiler import Form, Matrix, Word, add, cut, identity, move, natural, seed, unit


def to_word(n: int, e: Form) -> Word:
    natural(n)
    if e.op == "name":
        return seed(n, e)
    if e.op == "zero":
        return move(n, unit(e.d))
    if e.op in ("sup", "inf"):
        return (add if e.op == "sup" else cut)(identity(e.d), *(to_word(n, a) for a in e.args))
    t = e.matrix
    x = to_word(n, e.args[0])
    if e.op == "map":
        return add(t, x, move(n, unit(e.d)))
    return cut(t, unit(e.d), x)


def to_formula(n: int, x: Word) -> Form:
    if not x.common(n):
        raise ValueError("the fixed-level dictionary does not cover this word")
    if x.op == "base":
        zero = Matrix(x.d, ([0]*x.d for _ in range(x.d)))
        return Form("pre", x.d, matrix=zero, args=(Form("zero", x.d),))
    if x.op == "move":
        return Form("zero", x.d)
    if x.op == "seed":
        return x.form
    e, f = (to_formula(n, a) for a in x.args)
    if x.op == "add":
        image = Form("map", x.d, matrix=x.matrix, args=(e,))
        return Form("sup", x.d, args=(image, f))
    pull = Form("pre", x.d, matrix=x.matrix, args=(f,))
    return Form("inf", x.d, args=(e, pull))
