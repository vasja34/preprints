"""Exact bit protocols. Bounds are conditional on the hypotheses of the paper.

Only an oracle reply is requested. The caller supplies the shared language,
equal named weights, conservation and the indicated bracket. A transcript
cannot establish these promises. See inspect_lists for a finite answer key.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Callable

from compiler import Plan, Word, natural, rational

Oracle = Callable[[Word, Q], bool]


@dataclass(frozen=True)
class Bit:
    index: int
    q: Q
    yes: bool


@dataclass(frozen=True)
class Report:
    source: tuple[Bit, ...]
    target: tuple[Bit, ...]
    bounds: tuple[Q, Q] | None
    witness: Bit | None

    def __post_init__(self):
        if (self.bounds is None) == (self.witness is None):
            raise ValueError("return one kind of certificate")


def ask(oracle: Oracle, u: Word, q: Q) -> bool:
    value = oracle(u, q)
    if type(value) is not bool:
        raise ValueError("an exact yes or no is required")
    return value


def finish(plan: Plan, source: list[Bit], target: list[Bit], radius: Q,
           witness: Bit | None) -> Report:
    bounds = None if witness else (-len(plan.back)*radius, len(plan.front)*radius)
    return Report(tuple(source), tuple(target), bounds, witness)


def grid(plan: Plan, k: int, a: Oracle, b: Oracle) -> Report:
    """Query the entire fixed grid on both sides, even after finding a failure."""
    source, target, failed = [], [], None
    for index, u, q in plan.grid(k):
        first, second = ask(a, u, q), ask(b, u, q)
        source.append(Bit(index, q, first))
        target.append(Bit(index, q, second))
        if first and not second and failed is None:
            failed = source[-1]
    return finish(plan, source, target, Q(1, k), failed)


def bisect(u: Word, a: Oracle, low: Q, high: Q, rounds: int) -> list[tuple[Q, bool]]:
    low, high = rational(low), rational(high)
    if low > high:
        raise ValueError("reversed interval")
    log = []
    for _ in range(natural(rounds)):
        q = (low+high)/2
        hit = ask(a, u, q)
        log.append((q, hit))
        if hit:
            low = q
        else:
            high = q
    return log


def adaptive(plan: Plan, rounds: int, a: Oracle, b: Oracle) -> Report:
    """Store the source transcript once. Reuse its last yes on the target."""
    low, high = plan.bracket
    natural(rounds)
    source, target, failed = [], [], None
    for i, u in enumerate(plan.words):
        log = bisect(u, a, low, high, rounds)
        source.extend(Bit(i, q, yes) for q, yes in log)
        q = next((q for q, yes in reversed(log) if yes), None)
        if q is not None:
            answer = ask(b, u, q)
            target.append(Bit(i, q, answer))
            if not answer and failed is None:
                failed = Bit(i, q, True)
    return finish(plan, source, target, (high-low)/(2**rounds), failed)


def interval_reply(lo: Q, hi: Q, q: Q) -> bool | None:
    """For a guaranteed closed input interval, return None if the answer is unknown."""
    lo, hi, q = rational(lo), rational(hi), rational(q)
    if lo > hi:
        raise ValueError("reversed interval")
    if hi <= q:
        return False
    if q < lo:
        return True
    return None
