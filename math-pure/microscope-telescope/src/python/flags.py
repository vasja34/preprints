"""Nested two-level local witnesses, exact recovery bounds and arithmetic control."""
from __future__ import annotations

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from typing import Iterator

ZERO, HALF, THIRD = F(0), F(1, 2), F(1, 3)
LEVELS = range(3)  # O (outside), M (central only), H (both)
Atom = tuple[int, int, int]
Axis = tuple[int, int, int, int, bool]  # X, Y, ZB, ZA, auxiliary tag


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


def parameters(p: F, error: F = ZERO) -> tuple[F, F, bool]:
    require(0 < p <= HALF, "positive mass at most one half required")
    require(error >= 0, "error must be nonnegative")
    target = min(p**2, p**3 + F(1, 24))
    gap = max(ZERO, F(1, 24) - p**2*(1-p))
    return target, gap, 2*error < gap


def flags(p: F, t: F | None = None) -> dict[Atom, F]:
    """Weight per ordered atom. No orbit multiplicities are absorbed here."""
    target, _, _ = parameters(p)
    if t is None:
        t = target
    require(0 <= t <= p*p, "triple outside the pair bound")
    require(p <= THIRD or t == target, "the free triple control ends at one third")
    m = HALF, HALF-p, p
    if p <= THIRD:
        a, c = (p/2-p*p)/3, (p*p-t)/3
        weights = (
            (F(1, 12),),
            (F(1, 6)-(p*p+a-c), p*p+a-c),
            (F(1, 12)-4*a, 2*a-c, 2*c),
            (F(1, 6)-p/2, a, c, t),
        )
    table = {}
    for word in product(LEVELS, repeat=3):
        if p <= THIRD:
            value = weights[3-word.count(0)][word.count(2)]
        else:
            value = prod(m[i] for i in word) + F(prod(i-1 for i in word), 24)
        require(value >= 0, "negative atom")
        table[word] = value
    require(sum(table.values()) == 1, "unnormalized weights")
    for i, j in combinations(range(3), 2):
        for u, v in product(LEVELS, repeat=2):
            pair = sum(w for b, w in table.items() if b[i] == u and b[j] == v)
            require(pair == m[u]*m[v], "incorrect two-level marginal")
    require(sum(w for b, w in table.items() if all(b)) == F(1, 6), "central triple")
    require(table[2, 2, 2] == t, "raised triple")
    return table


def axes(p: F, table: dict[Atom, F]) -> dict[Axis, F]:
    result = {}
    for b, weight in table.items():
        for za, mass in enumerate((HALF, HALF-p, p)):
            for tag in (False, True):
                value = weight * mass * (2 if tag else 1)/3
                if value:
                    result[b + (za, tag)] = value
    require(sum(result.values()) == 1, "wrong axis total")
    inside = [(a, w) for a, w in result.items()
              if all(a[:3]) or (a[4] and sum(map(bool, a[:3])) == 2)]
    require(sum(w for _, w in inside) == THIRD, "wrong common cut")
    for i in range(3):
        require(sum(w for a, w in inside if not a[i]) == F(1, 18), "wrong loss")
    return result


def paired_axes(data: dict[Axis, F]) -> Iterator[tuple[Axis, Axis, F]]:
    """Sparse matching by splitting pieces. Each pair carries a slanted reference line."""
    groups = defaultdict(list)
    for a, w in sorted(data.items()):
        x, y, zb, za, _ = a
        groups[y, bool(x), bool(zb), bool(za)].append([a, w])
    for y, left, zb, za in sorted(groups):
        if not left:
            continue
        first = groups[y, True, zb, za]
        second = groups[y, False, not zb, not za]
        while first and second:
            value = min(first[-1][1], second[-1][1])
            yield first[-1][0], second[-1][0], value
            for group in (first, second):
                group[-1][1] -= value
                if not group[-1][1]:
                    group.pop()
    require(all(not g for g in groups.values()), "unpaired axes")


def ranks(p: F, table: dict[Atom, F]) -> dict[tuple[str, bool, str], F]:
    """Compute all field intersections from paired planes, including the reference."""
    data = axes(p, table)
    pairs = list(paired_axes(data))
    require(sum(x[2] for x in pairs) == HALF, "wrong reference rank")
    answer = {}
    for channel, raised in product("AB", (False, True)):
        indices = dict(X=0, Y=1, Z=3 if channel == "A" else 2)
        for length in range(4):
            for subset in combinations("XYZ", length):
                mask = "".join(subset)
                rows = [indices[k] for k in mask]
                plain = anchored = ZERO
                for left, right, w in pairs:
                    a, b = (all(axis[i] > int(raised) for i in rows) for axis in (left, right))
                    plain += w * (a+b)
                    anchored += w * (a and b)
                mass = p if raised else HALF
                triple = table[2, 2, 2] if raised else F(1, 6)
                expected = triple if length == 3 and channel == "B" else mass**length
                require(plain == expected, "incorrect positive meet")
                require(anchored == (HALF if not mask else mass/2 if mask == "Y" else 0),
                        "incorrect anchored meet")
                answer[channel, raised, mask] = plain
                answer[channel, raised, "R" + mask] = anchored
    return answer


def survival(lookup: dict, h: int, address, channel: str, raised: bool) -> F:
    address.validate(h)
    rows = "R"+address.panel
    k, i, j = address.k, address.i, address.j
    value = k * sum((1-lookup[channel, raised, r] for r in rows[:i]), ZERO)
    if k == h and j == len(rows)+1:
        value += lookup[channel, raised, rows] - lookup[channel, raised, rows[i:]]
    return value


def scan() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mass", type=F, default=F(1, 8))
    parser.add_argument("--error", type=F, default=ZERO, help="nonnegative absolute budget per sum")
    parser.add_argument("--triple", type=F, help="custom raised B rank for mass at most 1/3")
    parser.add_argument("--atoms", action="store_true", help="print the 27 ordered weights")
    args = parser.parse_args()
    p, e = args.mass, args.error
    try:
        _, gap, safe = parameters(p, e)
        table = flags(p, args.triple)
        measurements = ranks(p, table)
    except ValueError as exc:
        parser.error(str(exc))
    ab = p**3 + measurements["B", False, "XYZ"]
    ba = measurements["B", True, "XYZ"] + F(1, 8)
    print(f"p = {p} | uniform absolute gap {gap} | error {e} | uniform decision {safe}")
    print(f"chosen local model | h-S for AB {ab} | h-S for BA {ba} | distance {abs(ab-ba)}")
    if args.atoms:
        print("X Y ZB weight")
        for word, mass in table.items():
            print(*("OMH"[i] for i in word), mass)


if __name__ == "__main__":
    scan()
