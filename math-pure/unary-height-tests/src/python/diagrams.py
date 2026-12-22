"""Finite readings for a closure, an arrow, a section and a depth test."""
from __future__ import annotations

from itertools import product
from math import gcd

from compiler import natural

# Points use the printed order x, y. Names are labels for whole subspaces.
PLANE = frozenset(product(range(2), repeat=2))
LINES = {
    "0": frozenset({(0, 0)}),
    "E": frozenset((x, y) for x, y in PLANE if y == 0),
    "N": frozenset((x, y) for x, y in PLANE if x == 0),
    "D": frozenset((x, y) for x, y in PLANE if x == y),
    "P": PLANE,
}
LABELS = {points: label for label, points in LINES.items()}


def axes(a: int = 1, b: int = 0, full: bool = False) -> dict:
    """Return the four sizes |image|, |zero fibre|, |image+T|, |pullback in X|."""
    def row(x, y):
        return (a*x+b*y) % 2

    target = {0, 1} if full else {0}
    data = {}
    for name in ("E", "N"):
        values = [row(*v) for v in LINES[name]]
        joined = {(v+t) % 2 for v in values for t in target}
        data[name] = (len(set(values)), values.count(0), len(joined),
                      sum(v in target for v in values))
    return data


def closure(initial=("E", "N"), rules=("sum", "meet", "pull")) -> list[dict]:
    """Use all pairs present at the *start* of a round. Stop after a fixed point."""
    current, rules = set(initial), set(rules)
    if not current <= LINES.keys() or not rules <= {"sum", "meet", "pull"}:
        raise ValueError("unknown subspace or rule")
    rounds = []
    while True:
        added = {}

        def record(s, why):
            if (name := LABELS[s]) not in current:
                added.setdefault(name, why)

        for a, b in product(sorted(current), repeat=2):
            x, y = LINES[a], LINES[b]
            if "sum" in rules:
                record(frozenset(((i+k) % 2, (j+l) % 2) for (i, j), (k, l) in product(x, y)),
                       f"{a} + {b}")
            if "meet" in rules:
                record(x & y, f"{a} meet {b}")
        if "pull" in rules and "0" in current:
            record(frozenset((x, y) for x, y in PLANE if (x-y) % 2 == 0), "x-y = 0")
        rounds.append({"before": sorted(current), "added": added})
        if not added:
            return rounds
        current.update(added)


def chain(b: int = 1, image: int = 1, supplied: bool = True) -> dict:
    """Identity on levels. The source mark is at 1, its proposed mate at image."""
    if not natural(b) or image not in (0, 1, 2):
        raise ValueError("use a positive length and a valid level")
    if not supplied:
        return {"verdict": "no arrow supplied", "checks": []}
    cost_a, cost_b = (0, 1, 2), (0, 1, 1+b)
    checks = [(i, j, max(0, cost_a[i]-cost_a[j]), max(0, cost_b[i]-cost_b[j]))
              for i, j in product(range(3), repeat=2)]
    failure = next((v for v in checks if v[2] != v[3]), None)
    verdict = "mark mismatch" if image != 1 else "index mismatch" if failure else "agrees"
    return {"verdict": verdict, "square": (1, image), "checks": checks, "first_index": failure}


def sections() -> dict:
    """Use marks {a}, {a,b} inside {a,b,c}. Duplicate b only in a second drawing."""
    old = frozenset("abc")
    marks = (frozenset("a"), frozenset("ab"))
    covered = marks[0] | marks[1]
    all_sets = [frozenset(x for x, take in zip(sorted(old), bits) if take)
                for bits in product((False, True), repeat=3)]
    lost = [("".join(sorted(s)), "".join(sorted(t))) for s, t in product(all_sets, repeat=2)
            if (s <= t) != (s & covered <= t & covered)]
    forget = {"a": "a", "b1": "b", "b2": "b"}
    pull = {s: frozenset(k for k, v in forget.items() if v in s)
            for s in all_sets if s <= covered}
    return {"union": sorted(covered), "unreflected": lost,
            "covered_sources_lost": sum(set(s) <= covered for s, _ in lost),
            "pulled_marks": [sorted(pull[s]) for s in marks],
            "duplicate_preserves_order": all((s <= t) == (pull[s] <= pull[t])
                                              for s, t in product(pull, repeat=2))}


def valuation(p: int, t: int) -> int:
    if p not in (2, 3, 5, 7, 11, 13) or type(p) is not int:
        raise ValueError("choose p from 2, 3, 5, 7, 11, 13")
    if not t or type(t) is not int:
        raise ValueError("use a nonzero integer multiplier")
    v = 0
    while t % p == 0:
        v += 1
        t //= p
    return v


def depth(p: int, n: int, t: int) -> dict:
    """Cyclic counting analogue of the extra measured layer at a place p."""
    v = valuation(p, t)
    if not 1 <= natural(n) <= 256:
        raise ValueError("use a depth from 1 through 256")
    m = p**n
    size = gcd(t, m)
    return {"depth": n, "valuation": v, "kernel": size, "cokernel": size,
            "exponents": (min(n, v), min(n, v))}


def flags(p: int) -> tuple[int, ...]:
    """Successive sizes of kernels, using the actual row functions."""
    valuation(p, 1)
    s = set(product(range(p), repeat=2))
    sizes = [len(s)]
    for a, b in [(1, 1), (1, -1), (0, 2)]:
        s = {(x, y) for x, y in s if (a*x+b*y) % p == 0}
        sizes.append(len(s))
    return tuple(sizes)
