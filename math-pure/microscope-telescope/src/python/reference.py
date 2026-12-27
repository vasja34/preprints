"""Exact arithmetic for the two settings. No assumed equality for the parity cut."""
from __future__ import annotations

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from typing import Iterator

BASE = F(1, 2)
RAISED = F(1, 8)
PANELS = tuple("".join(a) for n in range(4) for a in combinations("XYZ", n))
SCALE = 1536
RADIUS = F(43, 3072)
CARD = {"AB": (259, 387), "BA": (192, 216)}


def check(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def depth(h: int) -> None:
    check(type(h) is int and h >= 2, "h must be an integer at least two")


@dataclass(frozen=True)
class Address:
    panel: str
    k: int
    i: int
    j: int

    def validate(self, h: int, anchor: bool = True) -> None:
        depth(h)
        check(self.panel in PANELS, "keep a subset of XYZ in that order")
        end = len(self.panel) + int(anchor) + 1
        check(all(type(a) is int for a in (self.k, self.i, self.j)), "integer address required")
        check(1 <= self.k <= h and 0 <= self.i <= self.j <= end, "address outside the experiment")
        check(anchor or self.panel == "XYZ", "unanchored control uses XYZ")


def addresses(h: int) -> Iterator[Address]:
    depth(h)
    for panel in PANELS:
        for k in range(1, h + 1):
            for i in range(len(panel) + 3):
                for j in range(i, len(panel) + 3):
                    yield Address(panel, k, i, j)


def key(h: int) -> Address:
    depth(h)
    return Address("XYZ", h, 1, 5)


@dataclass(frozen=True)
class Reading:
    """Constant plus two coefficients of the same unknowns throughout a run."""
    c: F = F(0)
    base: int = 0
    raised: int = 0

    def __add__(self, other: Reading) -> Reading:
        return Reading(self.c + other.c, self.base + other.base, self.raised + other.raised)

    def __sub__(self, other: Reading) -> Reading:
        return Reading(self.c - other.c, self.base - other.base, self.raised - other.raised)

    def evaluate(self, t0: F, t1: F) -> F:
        return self.c + self.base * t0 + self.raised * t1

    def bounds(self) -> tuple[F, F]:
        vertices = [self.evaluate(a, b) for a, b in product((F(1, 6), F(1, 4)), (F(0), F(1, 64)))]
        return min(vertices), max(vertices)


def rank(rows: str, channel: str, p: F) -> Reading:
    check(channel in ("A", "B") and p in (BASE, RAISED), "invalid channel or mass")
    check(rows.removeprefix("R") in PANELS, "unknown row list")
    if "R" in rows:
        if "X" in rows or "Z" in rows:
            return Reading()
        return Reading(p / 2 if "Y" in rows else BASE)
    if rows == "XYZ" and channel == "B":
        return Reading(base=1) if p == BASE else Reading(raised=1)
    return Reading(p ** len(rows))


def read(h: int, a: Address, channel: str, p: F, *, anchor: bool = True) -> Reading:
    """Evaluate the suffix formula, optionally on the positive-only control."""
    a.validate(h, anchor)
    rows = ("R" if anchor else "") + a.panel
    q = rank(rows, channel, p)
    total = Reading(a.k * sum((1 - rank(r, channel, p).c for r in rows[:a.i]), F(0)))
    if a.k == h and a.j == len(rows) + 1:
        return total + q - rank(rows[a.i:], channel, p)
    return total


def pool(h: int, a: Address, order: str, moved: bool) -> Reading:
    check(order in CARD and type(moved) is bool, "choose AB or BA and a setting")
    return read(h, a, order[0], RAISED if moved else BASE) + read(h, a, order[1], BASE)


def scaled_loss(h: int, order: str) -> tuple[F, F]:
    lo, hi = pool(h, key(h), order, True).bounds()
    return SCALE * (h - hi), SCALE * (h - lo)


def decode(h: int, z: F, error: F = F(0)) -> str:
    """An inclusive certified absolute error on the sum z, in full units."""
    depth(h)
    check(0 <= error < RADIUS, "error must be below 43/3072")
    loss, allowance = SCALE * (h - z), SCALE * error
    for order, (low, high) in CARD.items():
        if low - allowance <= loss <= high + allowance:
            return order
    return "reject"


def guarantee(b: F) -> F:
    check(0 < b < 1, "choose a comparison mass strictly between zero and one")
    return b - 3 * b**2 / 2


def masks(n: int) -> Iterator[frozenset[int]]:
    check(type(n) is int and n >= 1, "at least one position required")
    for digit in reversed(range((n - 1).bit_length())):
        yield frozenset(i for i in range(n) if i & (1 << digit))


def reference(h: int, n: int, size: int) -> F:
    depth(h)
    check(type(n) is int and type(size) is int and n >= 1 and 0 <= size <= n, "invalid mask size")
    return n * F(h, 2) - size * RAISED**3 - (n - size) * BASE**3


def identify(h: int, n: int, sums: list[F]) -> int:
    """Decode the bit schedule. Positions use zero-based labels."""
    depth(h)
    schedule = list(masks(n))
    check(len(sums) == len(schedule), "wrong number of sums")
    value = 0
    for mask, z in zip(schedule, sums):
        residual = reference(h, n, len(mask)) - z
        check(residual != F(85, 3072), "tied residual")
        value = 2 * value + int(residual < F(85, 3072))
    check(value < n, "unused label")
    return value


def scan(h: int, dump: bool = False) -> None:
    count = hits = 0
    if dump:
        print("panel\tk\ti\tj\tleft_mass\torder\tconstant\tt0_coefficient\tt1_coefficient")
    for a in addresses(h):
        single = read(h, a, "A", BASE) - read(h, a, "B", BASE)
        check((single != Reading()) == (a == key(h)), "unexpected single-channel dependence")
        for moved in (False, True):
            ab, ba = (pool(h, a, order, moved) for order in CARD)
            if dump:
                for name, r in (("AB", ab), ("BA", ba)):
                    print(a.panel or "-", a.k, a.i, a.j, RAISED if moved else BASE,
                          name, r.c, r.base, r.raised, sep="\t")
            count += 1
            if ab != ba:
                hits += 1
                check(moved and a == key(h) and (ba - ab).bounds()[0] == 2 * RADIUS,
                      "unexpected revealing sum or gap")
    check(count == 204 * h and hits == 1, "address count")
    check(all(scaled_loss(h, order) == CARD[order] for order in CARD), "loss cards")
    if not dump:
        print(f"h={h} | {count - hits} identical sums | {hits} different at (1/8, 1/2), {key(h)}")
        print("1536(h-S) | BA 192..216 | AB 259..387 | gap at least 43")
        print("Scanned the symbolic table, including all repeated and zero readings.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=2, help="prescribed top layer h")
    select = parser.add_mutually_exclusive_group()
    select.add_argument("--dump", action="store_true", help="tab-separated symbolic table for both orders")
    select.add_argument("--sum", type=F, help="decode a reported sum at the revealing address")
    parser.add_argument("--error", type=F, default=F(0), help="certified absolute error on --sum")
    args = parser.parse_args()
    try:
        if args.sum is None:
            check(args.error == 0, "--error requires --sum")
            scan(args.depth, args.dump)
        else:
            print(decode(args.depth, args.sum, args.error))
    except ValueError as exc:
        parser.error(str(exc))
