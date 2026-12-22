"""Run an exact exercise or write the one-coordinate words for a new input."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import diagrams
import layers
from residue import ResidueReader, names
from compiler import Word, compile_word, decode, encode, natural, rational
from dictionary import to_formula, to_word
from finite_model import inspect_lists, joined, product_term, two_marks
from protocol import adaptive, grid, interval_reply


def pos(k):
    if not natural(k):
        raise ValueError("k must be positive")
    return k


def pair_values(x: Word, plan, model):
    items = list(map(model.height, plan.words))
    d = len(plan.front)
    return {"size": len(model.run(x)), "H": model.height(x),
            "F": items[:d], "G": items[d:], "sum": sum(items, Q(0))}


def receipt(r, d: int, trace: bool):
    def entry(z):
        return (("F" + str(z.index+1)) if z.index < d else ("G" + str(1+z.index-d)), z.q, z.yes)

    result = {"A calls": len(r.source), "B calls": len(r.target)}
    if r.witness:
        result["first A yes refused by B"] = entry(r.witness)[:2]
    else:
        result["interval for H(A)-H(B)"] = r.bounds
    if trace:
        result.update({"A log": list(map(entry, r.source)), "B log": list(map(entry, r.target))})
    return result


def marks(o):
    x = product_term() if o.word == "pair" else joined()
    if x.d == 1 and o.order != "xz":
        raise ValueError("the sum has only one output")
    order = (1, 0) if o.order == "zx" else None
    plan = compile_word(x, order, level=1)
    a, b = two_marks(o.a), two_marks(o.b)
    # The two protocols only receive bit functions and the precomputed plan.
    if pos(o.k) > 1024 or natural(o.rounds) > 256:
        raise ValueError("this exercise permits k <= 1024 and rounds <= 256")
    fixed = grid(plan, o.k, a.yes, b.yes)
    adapted = adaptive(plan, o.rounds, a.yes, b.yes)
    # Separate answer key. Inspect heights only after taking both transcripts.
    if inspect_lists(x, a, b, order) != plan:
        raise ArithmeticError("the lists changed")
    return {"N": plan.radius, "word": o.word, "last": o.order[-1] if x.d == 2 else "sum",
            "grid": receipt(fixed, x.d, o.trace), "adaptive": receipt(adapted, x.d, o.trace),
            "A": pair_values(x, plan, a), "B": pair_values(x, plan, b)}


def read_word(path: Path) -> Word:
    def unique(pairs):
        d = {}
        for key, value in pairs:
            if key in d:
                raise ValueError("duplicate JSON key "+key)
            d[key] = value
        return d

    return decode(json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique))


def lists(o):
    x = read_word(o.file)
    order = tuple(o.order) if o.order is not None else None
    plan = compile_word(x, order, level=o.level)
    result = {"d": x.d, "m": len(plan.back), "width": x.width(), "N": plan.radius,
              "positions per side": len(plan.words)*(2*plan.radius*pos(o.k)+1)}
    if o.show:
        result.update(plan.encode())
    return result


def first_depth(o):
    """Compile any integer word. Optional examples use the same U,V marks as marks."""
    x = read_word(o.file)
    order = tuple(o.order) if o.order is not None else None
    s = layers.plan(x, o.p, o.width, order)
    out = {"p": o.p, "width used": s.w, "d": s.d, "m": s.m, "probes": len(s.probes),
           "positions per side": len(s.probes)*(pos(o.k)+1),
           "bounds if all yes answers transfer": s.bounds(o.k)}
    if o.show:
        out["probe trees"] = [encode(e) for e in s.probes]
    if o.evaluate:
        a = ResidueReader(o.p, 4, two_marks(o.a).names)
        b = ResidueReader(o.p, 4, two_marks(o.b).names)
        for node in layers.walk(x):
            if node.form is not None and not a.marks.issuperset(names(node.form)):
                raise ValueError("the four-channel exercise recognizes only U and V")
        out["coordinate order, read from the right"] = list(range(x.d)) if order is None else order
        bits = layers.compare(s, o.k, a, b)
        first = bits["rejected"]
        out["first refusal (probe numbered from 1, threshold)"] = (
            None if first is None else [first[0]+1, first[1]])
        out["certified interval in this exercise"] = bits["bounds"]
        # Read numerical values separately from the bit transcript.
        for label, reader in (("A", a), ("B", b)):
            table = [[reader.read(q) for q in layer] for layer in layers.layers(x, o.p, s.w, order)]
            v = [reader.read(e) for e in s.probes]
            sums = [sum(v[j:j+2*s.w], Q())-s.w for j in range(0,len(v),2*s.w)] if s.w else [
                Q(0)]*(s.d+s.m)
            height = sum((sum(row, Q()) for row in table), Q())-s.w*s.d
            if sum(sums[:s.d], Q()) != height:
                raise ArithmeticError("the block and unary routes disagree")
            out[label] = {"direct layers": table, "height": height, "unary probes": v,
                          "F": sums[:s.d], "G": sums[s.d:]}
        left, right = out["A"], out["B"]
        if sum(left["F"]+left["G"]) != sum(right["F"]+right["G"]):
            raise ArithmeticError("inconsistent paired totals")
        found = None
        if len(bits["trace"]) != out["positions per side"]:
            raise ArithmeticError("incomplete residue transcript")
        for posn, (i, q, u, v) in enumerate(bits["trace"]):
            if (i,q) != (posn//(o.k+1),Q(posn%(o.k+1),o.k)):
                raise ArithmeticError("incorrect probe or threshold order")
            if (u,v) != (q < left["unary probes"][i], q < right["unary probes"][i]):
                raise ArithmeticError("inconsistent threshold transcript")
            if u and not v and found is None:
                found = i,q
        expected = None if found is not None else (Q(-2*s.w*s.m, o.k), Q(2*s.w*s.d, o.k))
        if bits["bounds"] != expected:
            raise ArithmeticError("incorrect certificate for the bit transcript")
        if found != first:
            raise ArithmeticError("incorrect first refusal")
        if first is None:
            lo, hi = bits["bounds"]
            if not lo <= left["height"]-right["height"] <= hi:
                raise ArithmeticError("the certified interval misses the difference")
    return out


def convert(o):
    x = read_word(o.file)
    formula = to_formula(o.level, x)
    return {"formula": encode(formula), "word after return": encode(to_word(o.level, formula))}


def scalar(o):
    v = diagrams.valuation(o.p, o.t)
    joined_height = -min(Q(v), o.depth)
    fibre_height = -o.depth-joined_height
    return {"valuation": v, "J": joined_height, "K": fibre_height, "q": o.q,
            "J yes": o.q < joined_height, "K yes": o.q < fibre_height}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(required=True)

    def command(name, f, description):
        sub = actions.add_parser(name, help=description)
        sub.set_defaults(run=f)
        return sub

    c = command("compile", lists, "make a plan from a word, without any geometry")
    c.add_argument("file", type=Path)
    c.add_argument("--level", type=int, help="select the quotient language at this level")
    c.add_argument("--order", type=int, nargs="+", help="coordinate indices, last read first")
    c.add_argument("--k", type=int, default=2)
    c.add_argument("--show", action="store_true", help="write the full F and G trees")
    c = command("layers", first_depth, "compile integer moves to last-coordinate residue questions")
    c.add_argument("file", type=Path)
    c.add_argument("--p", type=int, default=2)
    c.add_argument("--width", type=int, help="integer upper bound on the syntactic width")
    c.add_argument("--order", type=int, nargs="+", help="coordinate indices, last read first")
    c.add_argument("--k", type=int, default=2)
    c.add_argument("--show", action="store_true", help="write each rational probe tree")
    c.add_argument("--evaluate", action="store_true", help="four channels with the names U and V")
    c.add_argument("--a", type=int, default=1, help="overlap in the first exercise")
    c.add_argument("--b", type=int, default=2, help="overlap in the second exercise")
    c = command("translate", convert, "go from a common word to a formula and back")
    c.add_argument("file", type=Path)
    c.add_argument("--level", type=int, default=1)
    c = command("marks", marks, "compare named planes in four binary positions")
    c.add_argument("--word", choices=("pair", "sum"), default="pair")
    c.add_argument("--order", choices=("xz", "zx"), default="xz", help="last read first")
    c.add_argument("--a", type=int, default=1)
    c.add_argument("--b", type=int, default=2)
    c.add_argument("--k", type=int, default=2)
    c.add_argument("--rounds", type=int, default=2)
    c.add_argument("--trace", action="store_true")
    c = command("scalar", scalar, "compute the two heights for a nonzero integer")
    c.add_argument("p", type=int)
    c.add_argument("t", type=int)
    c.add_argument("--depth", type=rational, default=Q(1))
    c.add_argument("--q", type=rational, default=Q(-1, 2), help="use --q=-1/2 for a negative fraction")
    c = command("interval", lambda o: {"reply": {True: "yes", False: "no", None: "undetermined"}[
        interval_reply(o.lo, o.hi, o.q)]}, "read a strict test with a known error bar")
    c.add_argument("--lo", type=rational, default=Q(-3, 4))
    c.add_argument("--hi", type=rational, default=Q(-1, 4))
    c.add_argument("--q", type=rational, default=Q(-1, 2))
    c = command("axes", lambda o: diagrams.axes(o.x, o.y, o.full), "count projections and fibres")
    c.add_argument("x", type=int)
    c.add_argument("y", type=int)
    c.add_argument("--full", action="store_true")
    c = command("closure", lambda o: diagrams.closure(o.start, o.rules), "close a marked plane")
    c.add_argument("--start", nargs="*", default=["E", "N"])
    c.add_argument("--rules", nargs="*", default=["sum", "meet", "pull"])
    c = command("chain", lambda o: diagrams.chain(o.length, o.image, not o.missing),
                "compare the square and all nine directed indices")
    c.add_argument("--length", type=int, default=1)
    c.add_argument("--image", type=int, default=1)
    c.add_argument("--missing", action="store_true")
    command("sections", lambda _: diagrams.sections(), "check section and duplication tables")
    c = command("depth", lambda o: diagrams.depth(o.p, o.n, o.t), "compare cyclic kernel sizes")
    c.add_argument("p", type=int)
    c.add_argument("n", type=int)
    c.add_argument("t", type=int)
    c = command("flags", lambda o: diagrams.flags(o.p), "count successive kernels of three rows")
    c.add_argument("p", type=int)
    opts = parser.parse_args()
    try:
        print(json.dumps(opts.run(opts), default=str, indent=2))
    except (OSError, ValueError, TypeError, ArithmeticError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
