"""An exhaustive oracle on small bounds, organized by invariant factors."""
from itertools import product
from math import isqrt, prod


def primes(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def grid(bound):
    return [(p, p**k) for p in primes(bound)
            for k in range(1, bound.bit_length()) if p**k <= bound]


def factor_lists(b, r, last=None):
    if not r:
        yield ()
        return
    for d in range(1, min(last or b, b) + 1):
        if last is None or last % d == 0:
            for tail in factor_lists(b // d, r - 1, d):
                yield (d,) + tail


def candidates(b, r):
    return {d: {u: sum(f % u == 0 for f in d) for _, u in grid(b)}
            for d in factor_lists(b, r)}


def reconstruct(cells, widths, r):
    return tuple(prod(p for p, u in cells if widths.get(u, 0) >= i)
                 for i in range(1, r + 1))


def corners(b, r, cells, x):
    d = prod(p**x[u] for p, u in cells)
    return [u for p, u in cells if x[u] > x.get(u * p, 0)
            or (x.get(u // p, r) > x[u] and p * d <= b)]


def solve(b, r, cells, transcript):
    """Return the least completion and any still unanswered corners.

    Replies outside the finite grid must be zero. Inputs are (prime, power,
    width) with a positive depth, e.g. (2, 8, 1).
    """
    x = {u: max((v for t, w, v in transcript if t == p and w >= u), default=0)
         for p, u in cells}
    for p, u, v in transcript:
        if p < 2 or p not in primes(p) or u < p or x.get(u, 0) != v or not 0 <= v <= r:
            return None
        w = u
        while w % p == 0:
            w //= p
        if w != 1:
            return None
    ds = reconstruct(cells, x, r)
    if prod(ds) > b:
        return None
    return ds, set(corners(b, r, cells, x)) - {u for _, u, _ in transcript}


def path(b, cells, read):
    """The hidden profile is available only through read(power)."""
    queries = []
    spent = 1
    exhausted = set()
    for p, u in cells:
        if p in exhausted or p * spent > b:
            continue
        # This is the next consecutive depth. Recheck the original cap.
        assert u <= b
        v = read(u)
        queries.append((p, u, v))
        spent *= p**v
        if v == 0:
            exhausted.add(p)
    return queries


def checked_table(b, r, count, depth, fixed):
    table = candidates(b, r)
    cells = grid(b)
    assert (len(table), len(primes(b)), len(cells)) == (count, depth, fixed)
    assert len({tuple(row.values()) for row in table.values()}) == count
    maximum = 0
    observed = set()
    for ds, row in table.items():
        assert reconstruct(cells, row, r) == ds
        # Derive the mandatory questions independently from pairwise differences.
        witnesses = set()
        for other, competitor in table.items():
            if ds == other:
                continue
            diff = [u for u in row if row[u] != competitor[u]]
            if len(diff) == 1:
                witnesses.add(diff[0])
        assert witnesses == set(corners(b, r, cells, row))
        observed.update(witnesses)
        replies = path(b, cells, row.__getitem__)
        trace = [u for _, u, _ in replies]
        assert len(set(trace)) == len(trace) and len(trace) <= depth
        assert solve(b, r, cells, replies) == (ds, set())
        assert [t for t in table if all(table[t][u] == row[u] for u in witnesses)] == [ds]
        assert [t for t in table if all(table[t][u] == row[u] for u in trace)] == [ds]
        maximum = max(maximum, len(trace))
        yield ds, row, trace, [u for _, u in cells if u in witnesses]
    assert observed == {u for _, u in cells}
    assert maximum == depth


def check_transcripts():
    b, r = 8, 2
    cells = grid(b)
    options = [(p, u, h) for p, u in cells + [(2, 16)] for h in range(3)]
    table = candidates(b, r)
    total = feasible = unique = 0
    # All streams of 0, 1, 2 or 3 replies. Repeated answers are allowed.
    for n in range(4):
        for stream in product(options, repeat=n):
            matches = [ds for ds, x in table.items()
                       if all(x.get(u, 0) == v for _, u, v in stream)]
            prediction = solve(b, r, cells, stream)
            assert bool(matches) == (prediction is not None)
            total += 1
            if prediction:
                feasible += 1
                ds, missing = prediction
                assert ds in matches and (not missing) == (len(matches) == 1)
                unique += int(not missing)
                for other in matches:
                    assert all(table[ds][u] <= table[other][u] for _, u in cells)
    for invalid in [[(2, 8, 1), (2, 4, 0)], [(2, 2, 3)], [(2, 2, -1)],
                    [(2, 16, 1)], [(3, 3, 1), (2, 4, 1)], [(4, 4, 0)], [(2, 6, 0)]]:
        assert solve(b, r, cells, invalid) is None
    cells = grid(16)
    assert solve(16, 1, cells, [(2, 2, 1), (2, 4, 1)]) == ((4,), {8, 3})
    assert solve(16, 1, cells, [(2, 16, 1)]) == ((16,), set())
    return total, feasible, unique
