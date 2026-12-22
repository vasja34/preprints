"""Reconstruct from the energies of (6.1), in exact rational arithmetic.

The device is a function on integer labels. The decoder never receives the
hidden matrix. A positive nonsquare discriminant raises NeedsRadicals.
A branch is never dropped merely because a square root is irrational.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reference import (OutsideImage, apply, assemble, dot, exact_decode, exact_readings,
                       exact_sqrt, leading_inverses, raw_decode, raw_readings, transpose)


def axes(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def plus(v, w):
    return tuple(a+b for a, b in zip(v, w, strict=True))


def energy(G, v):
    return dot(v, apply(G, v))


def labels(g):
    """First axes, first sums, partners, then strict cross sums, column by column."""
    if type(g) is not int or g < 1:
        raise ValueError("At least one pair is required")
    unit = axes(2*g)
    x, y = unit[:g], unit[g:]
    return (x + [plus(x[i], x[j]) for j in range(g) for i in range(j)] + y
            + [plus(x[i], y[j]) for j in range(g) for i in range(j)])


def unpack(g, replies):
    if len(replies) != len(labels(g)) or any(type(q) not in (int, F) for q in replies):
        raise ValueError("Supply g(g+1) exact integer or Fraction energies in the order of labels(g)")
    it = iter(map(F, replies))
    A = [[F(0)]*g for _ in range(g)]
    for i in range(g):
        A[i][i] = next(it)
    for j in range(g):
        for i in range(j):
            A[i][j] = A[j][i] = (next(it)-A[i][i]-A[j][j])/2
    diag = [next(it) for _ in range(g)]
    above = [[(next(it)-A[i][i]-diag[j])/2 for i in range(j)] for j in range(g)]
    return A, diag, above


def candidates(g, replies, trace=None):
    """Return every compatible Gram table or raise OutsideImage/NeedsRadicals.

    Column indices are zero-based in code. Each suffix stores complete columns
    j+1,...,g-1. Its j-th row gives the missing tail of column j by symmetry.
    """
    A, diag, above = unpack(g, replies)
    inverses = list(leading_inverses(A))
    suffixes = [[]]
    for j in reversed(range(g)):
        H = inverses[j]
        h = above[j] + [F(0)]
        # With h + t e_j the left side is a t² + 2 b t + hᵀ H h.
        a = H[j][j]
        b = dot(H[j], h)
        extensions = []
        for suffix in suffixes:
            tail = [col[j] for col in suffix]
            cross = [dot(row[j+1:], tail) for row in A[:j+1]]
            w = [-q for q in apply(H, cross)] + tail
            c = dot(h, apply(H, h)) + dot(w, apply(A, w)) + inverses[-1][j][j] - diag[j]
            discriminant = b*b-a*c
            if discriminant < 0:
                roots = []
            else:
                radius = exact_sqrt(discriminant)
                roots = [(-b+radius)/a]
                if radius:
                    roots.append((-b-radius)/a)
            if trace is not None:
                trace.append((j+1, tuple(tail), discriminant, tuple(roots)))
            for root in roots:
                head = apply(H, above[j]+[root])
                column = [w[i]+q for i, q in enumerate(head)] + tail
                extensions.append([column]+suffix)
        if not extensions:
            raise OutsideImage(f"No extension at column {j+1}")
        suffixes = extensions
    return [assemble(A, transpose(cols), inverses[-1]) for cols in suffixes]


def separator(tables):
    """Build one simultaneous integer separator from the surviving tables alone."""
    if len(tables) < 2:
        raise ValueError("Separation needs at least two candidates")
    unit = axes(len(tables[0]))
    tests = unit + [plus(x, y) for x, y in combinations(unit, 2)]
    pairs = list(combinations(tables, 2))
    handled = []
    v = tests[0]
    for G, K in pairs:
        if energy(G, v) == energy(K, v):
            w = next((x for x in tests if energy(G, x) != energy(K, x)), None)
            if w is None:
                raise ValueError("Repeated table in candidate list")
            # Each difference is a nonzero polynomial of degree at most two.
            for n in range(1, 2*(len(handled)+1)+2):
                trial = tuple(x+n*(y-x) for x, y in zip(v, w, strict=True))
                if energy(G, trial) != energy(K, trial) and all(
                        energy(P, trial) != energy(Q, trial) for P, Q in handled):
                    v = trial
                    break
            else:
                raise ArithmeticError("Could not separate the surviving pairs")
        handled.append((G, K))
    return v


def reconstruct(g, ask):
    """An energy device is a callable. Local calculations do not call it."""
    tables = candidates(g, [ask(v) for v in labels(g)])
    if len(tables) == 1:
        return tables[0]
    v = separator(tables)
    predicted = {energy(G, v): G for G in tables}
    if len(predicted) != len(tables):
        raise ArithmeticError("Ambiguous final direction")
    answer = ask(v)
    if type(answer) not in (int, F):
        raise ValueError("The final energy must also be exact")
    if answer not in predicted:
        raise OutsideImage("The last energy is inconsistent with the prefix")
    return predicted[answer]


def hidden_example(k):
    """For the setter only. Rows list the four arrows in Euclidean coordinates."""
    rows = [(1, 0, 0, 0), (1, 1, 0, 0), (k-1, -1, 1, -1), (1, 2, 0, 1)]
    return [[dot(u, v) for v in rows] for u in rows]


def demonstration():
    prefix = [1, 2, 5, 4, 6, 9]
    trace = []
    tables = candidates(2, prefix, trace)
    print("Six energies", prefix)
    for j, tail, quarter, roots in trace:
        print("Column", j, "tail", list(map(str,tail)), "b²−ac", quarter,
              "diagonal options", list(map(str,roots)))
    direction = separator(tables)
    print("Separate with", direction, "giving", [str(energy(G, direction)) for G in tables])
    for k in (2, 0):
        G = hidden_example(k)
        requests = []
        def device(label):
            requests.append(label)
            return energy(G, label)
        found = reconstruct(2, device)
        raw = raw_readings(G)
        mixed = raw_decode(raw)
        error = max(abs(u-v) for x, y in zip(mixed, G) for u, v in zip(x, y))
        if (len(requests) != 7 or requests[-1] != direction or found != G or
                exact_decode(exact_readings(G)) != found or raw.count() != 6 or error > 1e-11):
            raise ArithmeticError("Reconstruction mismatch")
        print("Seven energies and six mixed replies agree. Predicted walk",
              energy(found, direction), "maximum numerical discrepancy", f"{error:.3g}")


def changed_receipt():
    """Check the second exercise against fresh observations of both possible frames."""
    prefix = [1, 2, 5, 7, 6, 11]
    tables = candidates(2, prefix)
    walk = (1, 0, 1, 0)
    if len(tables) != 2 or sorted(energy(t, walk) for t in tables) != [4, 12]:
        raise ArithmeticError("Wrong predictions for the changed measurements")
    print("Changed energies", prefix, "predict 12 or 4")
    for h in (2, -2):
        rows = [(1, 0, 0, 0), (1, 1, 0, 0), (h, 1, 1, -1), (2, 1, 0, 1)]
        G = [[dot(u, v) for v in rows] for u in rows]
        if [energy(G, v) for v in labels(2)] != prefix:
            raise ArithmeticError("Setter has the wrong table")
        asked = []

        def measure(v):
            asked.append(v)
            return energy(G, v)

        recovered = reconstruct(2, measure)
        raw = raw_readings(G)
        error = max(abs(u-v) for row, target in zip(raw_decode(raw), G, strict=True)
                    for u, v in zip(row, target, strict=True))
        if (recovered != G or G not in tables or exact_decode(exact_readings(G)) != G
                or len(asked) != 7 or raw.count() != 6 or not error < 1e-11):
            raise ArithmeticError("Changed table mismatch")
        print("Changed table, B21", G[1][2], "sum", energy(recovered, walk),
              "mixed discrepancy", f"{error:.3g}")
    bad = [1, 2, 5, 2, 6, 11]
    trace = []
    try:
        candidates(2, bad, trace)
    except OutsideImage as exc:
        if sorted(q for j, _, q, roots in trace if j == 1 and not roots) != [-9, -1]:
            raise ArithmeticError("Unexpected reason for refusal") from exc
        print("Refused", bad, "squares -1 and -9. No seventh question.")
    else:
        raise ArithmeticError("Accepted inconsistent data")


if __name__ == "__main__":
    demonstration()
    changed_receipt()
