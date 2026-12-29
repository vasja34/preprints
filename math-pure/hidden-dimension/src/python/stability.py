"""Exact tests for the uniqueness simplex and the two transport estimates."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tail import trees


def chart(n, cells, triangle):
    # Return H, lower diagonals, then the individual defect counts (vacancies first).
    a = dict(zip(cells, triangle, strict=True))
    z = []
    for j in range(2, n+1):
        outgoing = sum(a[j, i] for i in range(j, n+1))
        incoming = sum(a[i, j] for i in range(1, j+1))
        z.append(2 * outgoing - incoming)
        z.extend(a[i, j] for i in range(1, j-1))
    return [a[n, n] - sum(z), *(a[i, i] for i in range(1, n)), *z]


def combine(weights, basis):
    return tuple(sum(a*b for a, b in zip(weights, column, strict=True))
                 for column in zip(*basis, strict=True))


def distance(a, b):
    # L1 on arrays divided by ambient dimension. There is no padded row here.
    x, y = sum(a), sum(b)
    return Q(sum(abs(i*y-j*x) for i, j in zip(a, b, strict=True)), 2*x*y)


def two_sources(a, b, mass_a, mass_b, targets):
    """Minimize distance by sending a to the largest savings over b first."""
    assert sum(t for t, _ in targets) == mass_a + mass_b
    cost = Q(0)
    order = sorted((distance(a, v)-distance(b, v), distance(b, v), t)
                   for t, v in targets)
    for diff, baseline, weight in order:
        take_a = min(weight, mass_a)
        cost += take_a*diff + weight*baseline
        mass_a -= take_a
        mass_b -= weight - take_a
    assert mass_a == mass_b == 0
    return cost


def check(n):
    cells, all_trees = trees(n)
    vectors = [chart(n, cells, a) for a in all_trees]
    good = {tuple(z): a for z, a in zip(vectors, all_trees, strict=True) if z[0] >= 0}
    eye = [tuple(int(i == j) for j in range(len(cells))) for i in range(len(cells))]
    assert len(good) == sum(z[0] >= 0 for z in vectors) == len(cells)
    basis = [good[e] for e in eye]
    for v in eye:
        assert combine(chart(n, cells, v), basis) == v
    full = basis[0]
    s = 2**(n-1)
    assert sum(full) == s
    ratios, changes = [], []
    for a, z in zip(all_trees, vectors, strict=True):
        assert combine(z, basis) == a
        if z[0] >= 0:
            continue
        # Pair each negative tree with exactly enough complete trees to obtain H=0.
        r = -z[0]
        t = sum(a)
        targets = [(count*sum(g), g) for count, g in zip(z, basis, strict=True) if count > 0]
        assert all(sum(g) < s and g != a for _, g in targets)
        cost = two_sources(a, full, t, r*s, targets)
        ratios.append(cost / (r*s))
        changes.append(Q(t+r*s, r*s))
    if n < 3:
        assert not ratios
    else:
        k = 2**((n-1)//2)
        assert min(changes) == 1 + Q(k, 2*s*(k-1))
        assert max(changes) == 2 - Q(2, s)
        assert max(ratios) == (Q(3, 8) if n == 3 else Q(8*s-16, s*(s+4)))
    if n >= 2:
        singleton = basis[1]
        assert distance(full, singleton) == 1
        for k in (1, 2, 11, 1000000):
            packed = tuple(k*a+b for a, b in zip(full, singleton, strict=True))
            w = Q(k*s, k*s+1)
            p = 1 / (2*w)
            eps = p - Q(1, 2)
            cost = two_sources(packed, singleton, p, 1-p, [(Q(1, 2), v) for v in (full, singleton)])
            assert cost == 2*w*eps and p > Q(1, 2)
    return len(all_trees), len(ratios), max(ratios, default=0)


def tests():
    report = [check(n) for n in range(1, 7)]
    assert [count for count, _, _ in report] == [1, 3, 8, 27, 169, 2874]
    assert sum(bad for _, bad, _ in report) == 3026
    print("Last cutoff, n=1..6: tree count, negative count, largest split transport ratio")
    for n, (count, bad, ratio) in enumerate(report, 1):
        print(n, count, bad, ratio)


if __name__ == "__main__":
    tests()
