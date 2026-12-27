"""Executable regressions for the printed decisions and their limits."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product, permutations, combinations
from math import log, prod, sqrt, erfc
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("reference", ROOT / "src/python/reference.py")
ref = module_from_spec(spec)
spec.loader.exec_module(ref)


def entries(d, name):
    n = ref.NAMES.index(name)
    return {q: F(ref.bases(q, d)[n], d if name in "MUF" else 1)
            for q in product(range(d), repeat=4)}


def coin(q, k, p):
    a, b, i, j = q
    if a ^ i != b ^ j:
        return F(0)
    h = (a ^ i).bit_count()
    return p ** h * (1 - p) ** (k - h)


def independent(t, q, k):
    columns = zip(*(map(int, format(i, f"0{k}b")) for i in q))
    return prod(t[tuple(c)] for c in columns)


def slide(q, n=8):
    return tuple((i + 1) % n for i in q)


def failures(t):
    return {q for q in product(range(8), repeat=4)
            if independent(t, q, 3) != independent(t, slide(q), 3)}


def test_ordinary_and_joint_trips():
    a, f = F(1, 4), F(1, 2)
    for q, p, before, after in [
            ((5, 5, 0, 0), a, 3, 1), ((4, 4, 0, 0), a, 9, 9),
            ((5, 5, 0, 0), f, 8, 8), ((0, 1, 2, 3), f, 8, 0),
            ((6, 6, 3, 3), a, 3, 3), ((1, 3, 0, 2), f, 8, 0),
            ((1, 6, 3, 4), a, 9, 0), ((2, 7, 1, 4), a, 3, 0)]:
        assert coin(q, 3, p) == F(before, 64)
        assert coin(slide(q), 3, p) == F(after, 64)
    assert sorted(coin((i, i, 0, 0), 3, a) * 64 for i in range(8)) == [1, 3, 3, 3, 9, 9, 9, 27]
    assert all(coin((b, b, i, i), 3, f) == F(1, 8) for i, b in product(range(8), repeat=2))
    t = entries(2, "F")
    for k in (2, 3):
        for q in product(range(2**k), repeat=4):
            assert independent(t, q, k) == coin(q, k, f)


def test_square_all_renamings_and_carry():
    f = F(1, 2)
    for q in product(range(4), repeat=4):
        old = coin(q, 2, f)
        for perm in permutations(range(4)):
            assert old == coin(tuple(perm[x] for x in q), 2, f)
    assert ref.cube_edge() == [1, 0, 2, 3, 4, 5, 6, 7]
    for d in (3, 4, 5):
        for x, y in product(range(d), repeat=2):
            lowered = x*d + (y-1) % d
            assert divmod((lowered+1) % (d*d), d) == ((x+(y == 0)) % d, y)


def test_early_rejection_is_not_a_specific_witness():
    identity, dephase, fair = (entries(2, n) for n in "IDF")
    half = {q:(identity[q]+dephase[q])/2 for q in identity}
    biased = {q:(identity[q]+fair[q])/2 for q in identity}
    reads = [(0, 1, 0, 0), (0, 1, 0, 1)]
    assert [half[q] for q in reads] == [fair[q] for q in reads] == [0, F(1, 2)]
    assert all(entries(2, name)[reads[1]] != F(1, 2) for name in "IDMU")
    bad, other = failures(fair), failures(half)
    assert (len(bad), len(other)) == (384, 32) and not bad.intersection(other)
    first = min(failures(biased))
    assert first == (0, 0, 1, 1)
    assert [independent(biased, q, 3)*64 for q in [first, slide(first)]] == [9, 3]
    assert all(not failures(entries(2, name)) for name in "IDMUT")
    # The transpose passes permutation comparisons but fails complete positivity.
    assert not ref.psd([[1,0,0,0], [0,0,1,0], [0,1,0,0], [0,0,0,1]])


def test_coherence_and_common_coin():
    assert F(1, 2)**2 == F(1, 4)
    for i, j in product(range(8), repeat=2):
        h = (i ^ j).bit_count()
        shared = F(1) if not h else F(1, 2)
        separate = F(1, 2)**h
        assert (shared == separate) == (h <= 1)


def test_rank_calibration_and_lost_pairs():
    for m, s, t in product((2, 3, 8, 9), (1, 2), (0, 1, 2)):
        counts = Counter((w == 0, w == s-1) for w in range(m))
        entropy = -sum(n/m*log(n/m) for n in counts.values())
        h, r = ref.joint_answer(m, s, t)
        assert h == pytest.approx(entropy)
        assert r == pytest.approx(erfc(t / sqrt(2*entropy))/2)
        assert (r == .5) == (t == 0)
        assert (r == ref.joint_answer(m, 1, t)[1]) == (s == 1 or m == 2 or t == 0)
    assert [round(ref.joint_answer(8, s, 1)[1], 8) for s in (1, 2)] == [.05164037, .12182127]
    assert not ref.sufficient_pairs(2)
    for m in (3, 8, 9):
        assert ref.sufficient_pairs(m) == [15, 31, 47, 63]
    for x, y, r, n in [("0101", "0121", 0, 0), ("0101", "0102", 1, 0),
                       ("0011", "0012", 2, 3), ("1100", "1200", 3, 2)]:
        diff = [j for j, (a, b) in enumerate(ref.SLOTS) if (x[a]==x[b]) != (y[a]==y[b])]
        assert diff == [r]
        assert ref.bases(tuple(map(int, x)), 3)[n] != ref.bases(tuple(map(int, y)), 3)[n]


def fixed(d, z):
    return [q for q in product(range(d), repeat=4)
            if q[0] < q[1] or (q[0] == q[1] != z and q[2] <= q[3])]


def recover(t, d, z):
    known = {q:t[q] for q in fixed(d, z)}
    for (a,b,i,j), v in list(known.items()):
        known[b,a,j,i] = v.conjugate()
    for i,j in product(range(d), repeat=2):
        known[z,z,i,j] = (i==j)-sum(known[a,a,i,j] for a in range(d) if a!=z)
    return known


@pytest.mark.parametrize("d", [2,3,4])
def test_identity_tree_and_exact_completion(d):
    models = [entries(d,n) for n in "IDMU"]
    for z in range(d):
        assert len(fixed(d,z)) == (d**4-d)//2
        for t in models:
            assert recover(t, d, z) == t
        # A complex diagonal unitary tests conjugation on reversal.
        complex_map = {q:v*(1j)**(q[0]-q[1]) for q,v in models[0].items()}
        assert recover(complex_map, d, z) == complex_map
    q0, q1, q2 = (0,0,0,0), (0,1,0,1), (0,1,0,0)
    assert len({(t[q0], t[q1 if t[q0]==1 else q2]) for t in models}) == 4
    assert all(len({(t[x],t[y]) for t in models}) < 4 for x,y in combinations(models[0],2))
    assert len({(t[q0],t[q1],t[q2]) for t in models}) == 4


def test_all_binary_address_sets():
    groups = defaultdict(set)
    for q in product(range(2),repeat=4):
        a,b,i,j = q
        key = min(q,(b,a,j,i)) if a!=b else tuple(sorted((i,j)))
        groups[key].add(q)
    counts = Counter()
    for n in range(1<<16):
        if all(any(n>>int("".join(map(str,q)),2)&1 for q in g) for g in groups.values()):
            counts[n.bit_count()] += 1
    assert [counts[i] for i in range(17)] == ref.coverage_profile()
    assert sum(counts.values()) == 10935 and counts[7] == 256 and min(counts)==7


def test_stability_budget_and_failure():
    limit = F(1,4)**5/32/140
    assert limit == F(1,4587520)
    assert 8960*limit == F(1,512)
    for power in (26,25,20,1):
        lam = F(1, 2**power)
        def value(i,j):
            return (1-lam)**((i^j).bit_count())
        defect = max(abs(value(i,j)-value(*slide((i,j)))) for i,j in product(range(8),repeat=2))
        assert (defect <= limit) == (power >= 25)
        assert 0 < lam <= 8960*defect


def test_control_rejects_changed_record_and_singular_pivots():
    with pytest.raises(ValueError, match="differ"):
        ref.compare("exact\t7\n","exact\t6\n")
    assert ref.psd([[0,0],[0,1]]) and ref.psd([[1,1],[1,1]])
    assert not ref.psd([[0,1],[1,1]]) and not ref.psd([[1,0],[1,1]])
    assert not ref.psd([[1,2],[2,1]])
