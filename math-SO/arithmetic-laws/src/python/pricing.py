"""Optimal observation trees by a direct search on finite sets of alternatives.

There is a single representative with b>0 and 0<=d<mb per answer class.
No prime-restriction or priority assumption is used by the tree optimizer.
"""

from functools import lru_cache
from math import isqrt


def representatives(m, t, n, cap):
    """Solve for the missing column using the determinant equation."""
    for b in range(1, cap + 1):
        for d in range(m * b):
            a = t - d
            c, rem = divmod(a * d - n, b)
            if rem == 0 and c % m == 0:
                yield (a, b, c, d)


def optimum(inputs, m, cap):
    target = 0
    queries = {}
    for i, (_, b, _, d) in enumerate(inputs):
        if b == 1:
            target |= 1 << i
        for k in range(1, cap + 1):
            if b % k == 0:
                r = d % (m * k)
                queries[k, r] = queries.get((k, r), 0) | (1 << i)
    tests = tuple(set(queries.values()))

    @lru_cache(None)
    def depth(mask):
        if mask & target in (0, mask):
            return 0
        splits = {mask & yes for yes in tests if mask & yes not in (0, mask)}
        if not splits:
            raise ArithmeticError("mixed state survives every available question")
        return 1 + min(max(depth(t), depth(mask ^ t)) for t in splits)

    full = (1 << len(inputs)) - 1
    costs = {}
    for s in sorted({d % m for _, _, _, d in inputs}):
        selected = sum(1 << i for i, row in enumerate(inputs) if row[3] % m == s)
        costs[s] = depth(selected)
    return costs, depth(full)


def prices(m, t, n, cap, *, exhaustive):
    rows = list(representatives(m, t, n, cap))
    if not rows:
        return
    # Each alternate b=p is silent except on its own normalized key.
    reported = {d: [] for _, b, _, d in rows if b == 1}
    for _, b, _, d in rows:
        if b > 1 and all(b % k for k in range(2, isqrt(b) + 1)):
            reported[d % m].append(f"{b}:{d}")
    costs = {s: len(keys) for s, keys in reported.items()}
    high = [c for c in costs.values() if c]
    bill = max((v + min(sum(1 for c in high if c >= v), len(high) - 1) for v in high), default=0)
    if exhaustive and optimum(rows, m, cap) != (costs, bill):
        raise ArithmeticError(f"tree disagrees at {m},{t},{n},{cap}")
    for s, keys in reported.items():
        yield m, t, n, cap, len(rows), s, costs[s], len(high), bill, " ".join(keys)


def decisions(point=None):
    yield "m,t,n,H,classes,s,known,active,withheld,tests"
    if point:
        yield from prices(*point, exhaustive=False)
        return
    for m in range(1, 13):
        for t in (0, 1):
            for n in range(1, 13):
                for h in range(1, 7):
                    yield from prices(m, t, n, h, exhaustive=True)
