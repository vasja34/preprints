"""Unordered partitions and feasibility checks independent of the binary tree table."""
from functools import cache


def slots(i):
    """Smallest power of two at least i+1, for a positive i."""
    return 1 << i.bit_length()


@cache
def unordered(total, hi, lo=1):
    if total == 0:
        return ((),)
    return tuple((a,) + t for a in range(lo, min(total, hi) + 1)
                 for t in unordered(total - a, hi, a))


@cache
def frontier(m, total):
    # Keep the first list at each possible (width, slot cost), in sorted order.
    by_cost = {}
    for parts in unordered(total, m-1):
        key = (total + len(parts), sum(map(slots, parts)))
        by_cost.setdefault(key, parts)
    return tuple((w, s, x) for (w, s), x in by_cost.items())


@cache
def min_width(m, c, d):
    # Failure costs more than any width in the experiment.
    return min((w for w, s, _ in frontier(m, c) if s <= 2**d), default=10**6)


@cache
def first_tree(m, c, k, d):
    if min_width(m, c, d) > k:
        return "-"
    if c < m and c+1 <= min(k, 2**d):
        return str(c)
    # Try only the smallest left width that a partition can justify.
    # If it fails on the right, no larger allocation on the left can help.
    for a in range(1, c):
        j = min_width(m, a, d-1)
        if j + min_width(m, c-a, d-1) <= k:
            left, right = first_tree(m, a, j, d-1), first_tree(m, c-a, k-j, d-1)
            if "-" in (left, right):
                raise ValueError("inconsistent allocation")
            return f"({left}+{right})"
    raise ValueError("a feasible list should admit a root split")


@cache
def cheapest(m, total, width, overhead=0):
    pair = min(((s, x) for w, s, x in frontier(m, total) if w <= width), default=None)
    if pair is None:
        return "-", 0
    return "+".join(map(str, pair[1])), pair[0]+overhead


def plan(m, c, k, d):
    if not (2 <= m <= 12 and m <= c <= 24 and 1 <= k <= 48 and 0 <= d <= 7):
        raise ValueError("outside the control domain")
    u, s = cheapest(m, c, k)
    v, q = cheapest(m, c-m+1, k-m-3, 2*slots(m+1))
    pair, ray = 0 < s <= 2**d, 0 < q <= 2**d
    tree = first_tree(m, c, k, d)
    if (tree != "-") != pair or (ray and not pair):
        raise ValueError("disagreement of the criteria")
    region = "intervals" if ray else "points" if pair else "constants"
    return m, c, k, d, tree, u, s, v, q, region


def plans():
    yield "threshold,level,leaves,depth,tree,ordinary,slots,residual,charged_slots,region"
    for m in range(2, 9):
        for d in range(8):
            for c in range(m, 25):
                for k in range(1, 33):
                    yield plan(m, c, k, d)


def signed():
    yield "threshold,level,leaves,depth,rows,positive,off_diagonal"
    for m in range(2, 9):
        for c in range(m, 25):
            costs = frontier(m, c)
            width = min(w for w, _, _ in costs)
            d = (min(s for _, s, _ in costs)-1).bit_length()
            # Count all possible excesses via their multiplicities.
            counts = {x: 21-abs(x) for x in range(-20, 21)}
            yield m, c, width, d, sum(counts.values()), counts[0], 0


def capacity():
    yield "threshold,leaves,depth,syntax_bound,packing_max"
    # Iterate by permitted block size, never by the last binary fork.
    for m in range(2, 13):
        reach = {(0, 0): 0}
        for i in range(1, m):
            bounds = {}
            for (w, s), covered in reach.items():
                for n in range((40-w)//(i+1)+1):
                    a, b = w+n*(i+1), s+n*slots(i)
                    if b > 128:
                        break
                    bounds[a, b] = max(bounds.get((a, b), 0), covered+n*i)
            reach = bounds
        for d in range(8):
            for k in range(1, 41):
                top = max(x for (w, s), x in reach.items() if w <= k and s <= 2**d)
                yield m, k, d, top, top


def codes(rows):
    mapping = {}
    return tuple(mapping.setdefault(q, len(mapping)) for q in rows)


def stages():
    """Build factor pairs by joining actual children. Then compare all suffix readings."""
    yield "threshold,period,leaves,representatives,before_context,refinement_rounds,classes"
    for m in range(2, 8):
        for p in range(2, 6):
            yield from partition_counts(m, p)


def partition_counts(m, p):
    cutoff = m+2
    states = [(c, a) for c in range(m+2)
              for a in range(cutoff+p if c < m else p) if c+a]
    idx = {s: i for i, s in enumerate(states)}
    children = [[] for _ in states]
    for i, (c, a) in enumerate(states):
        for j, (e, b) in enumerate(states):
            n, size = c+e, a+b
            key = n, size if n < m else size % p
            if key in idx:
                children[idx[key]].append((i, j))

    def next_state(n, a):
        if n >= m:
            return idx[min(n, m+1), a % p]
        if a >= cutoff+p:
            a -= p
        return idx[n, a]

    succ = [(next_state(c+1, a), next_state(c, a+1)) for c, a in states]
    labels = [(0,) * len(states)]
    for k in range(1, m+3):
        # Each bit represents one ordered pair of child classes.
        signatures = []
        for i, pairs in enumerate(children):
            recorded = [labels[-1][i]]
            for j in range(1, k):
                left, right = labels[j], labels[k-j]
                mask = 0
                for x, y in pairs:
                    mask |= 1 << (left[x]*len(states)+right[y])
                recorded.append(mask)
            signatures.append(tuple(recorded))
        current = codes(signatures)
        before, rounds = len(set(current)), 0
        while True:
            step = codes((old, current[x], current[y]) for old, (x, y) in zip(current, succ))
            if step == current:
                break
            rounds += 1
            current = step
        labels.append(current)
        yield m, p, k, len(states), before, rounds, len(set(current))
