"""Independent small inputs, wrong claims, and bit-order controls."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import os
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import cards as c


def test_sphere_by_actual_answers():
    # Check sizes of all joint fibres at order two rather than reading the input rank.
    k = 2
    words = list(product(range(4), repeat=2))
    answers = [[c.question(k, a, x, y) for x, y in words] for a in range(16)]
    for a, b in product(range(16), repeat=2):
        joint = list(zip(answers[a], answers[b], strict=True))
        sizes = {joint.count(t) for t in set(joint)}
        r = c.rank(k, a ^ b)
        assert sizes == {4 >> r}
        assert c.ruler(k, a, b, 3) == r * 9
    assert [c.question(2, a, 1, 3) for a in (0, 1, 9)] == [1, 0, 2]


def test_line_and_plane():
    assert c.plane(25, 20, 32, 18, 34) == ("inside", (3, -3, 4, -4), 0)
    assert c.plane(29, 24, 36, 22, 38) == ("outside", (3, -3, 4, -4), 4)
    assert c.plane(30, 35, 27, 21, 41) == ("outside", (-2, 2, 5, -5), 1)
    assert c.plane(25, 20, 34, 18, 34) == ("unbalanced", (3, -4, 4, -4), None)
    assert c.plane(30, 35, 27, 21, 39)[0] == "unbalanced"
    # Reversed genuine one-axis observation, plus a fresh independent perpendicular axis.
    assert c.plane(1, 4, 2, 2, 2)[1] == (-1, 0, 0, 0)
    state, replies, r = c.plane(26, 31, 19, 33, 17)
    assert state == "unbalanced" and r is None
    assert replies == (-2, 4, -3, 5) and 26 - 2**2 - 3**2 == 13
    with pytest.raises(ValueError, match="negative residual"):
        c.plane(0, 0, 2, 1, 1)
    with pytest.raises(ValueError, match="negative squared"):
        c.plane(1, -1, 2, 2, 2)


def test_every_two_by_two_recording_of_the_sharp_form():
    for t in (6, 7, 9, 11, 13, 14):
        pairs = tuple(c.partner_pairs(2, t))
        assert len(pairs) == 8
        assert sorted(x for pair in pairs for x in pair) == list(range(16))
        bound, masks, beta = c.sharp(2, [t])
        assert bound == 2 and beta == 3 and len(masks) == 6
        # Work with unscaled ±1 coordinates. Each squared cost is 12 times the normalized cost.
        f = [tuple((-1)**c.parity(a & b) for b in masks) for a in range(16)]
        assert c.audit_recording(2, t, f, cap=12) == ((24, 0, t), 24)
        assert sorted(c.changes(masks, x) for x in c.edges(2)) == [2]*3 + [3]*6
    assert c.changes(c.sharp(2, [9])[1], 6) == 4
    assert c.changes(c.sharp(2, [6])[1], 6) == 6


def test_frequency_decomposition():
    # Use a nonsymmetric two-coordinate recording with no imposed translation symmetry.
    f = [((a*a + 3) % 7, (2*a + 1) % 5) for a in range(16)]
    def weight(b):
        return sum(sum((-1)**c.trace(2, b, a) * f[a][i] for a in range(16))**2
                   for i in range(2))
    def energy(d):
        lhs = sum((f[a][i] - f[a ^ d][i])**2 for a in range(16) for i in range(2))
        assert 16*lhs == 4*sum(c.trace(2, b, d)*weight(b) for b in range(16))
        return lhs
    values = [energy(d) for d in range(16)]
    for t in (6, 7, 9, 11, 13, 14):
        assert 3*values[t] <= sum(values[c.compose(2, t, p)] for p in c.edges(2, True))


def test_counterexamples_and_ties():
    diagonal = [(i & 1, i >> 3) for i in range(16)]
    with pytest.raises(ValueError, match="cap exceeded on 0 to 15"):
        c.audit_recording(2, 9, diagonal)
    f = [(0 if i == 0 else 2 if i == 9 else 1,) for i in range(16)]
    assert (f[0][0]-f[9][0])**2 == 4 > c.factor(2)
    assert c.audit_recording(2, 9, f) == ((0, 1, 8), Q(1, 2))
    assert c.audit_recording(2, 9, [(0,)]*16, 0) == ((0, 0, 9), 0)
    tied = [(int(a in {8, 9, 10, 12, 14, 15}),) for a in range(16)]
    assert c.audit_recording(2, 9, tied) == ((0, 2, 11), Q(3, 4))
    with pytest.raises(ValueError, match="negative cap"):
        c.audit_recording(2, 9, tied, -1)
    nil = [c.transpose(2, c.dyad(2, u, v)) for u, v in [(1, 2), (2, 1), (3, 3)]]
    assert {c.changes(nil, p) for p in c.edges(2, True)} == {1}
    turn = c.columns(2, [2, 3])
    assert c.changes(nil, turn) == 3 > c.factor(2)
    with pytest.raises(ValueError, match="one record"):
        c.audit_recording(2, 9, f[:-1])
    with pytest.raises(ValueError, match="singular"):
        list(c.partner_pairs(2, 15))


def test_field_families_and_left_translates():
    for k in (1, 2, 3, 4):
        n = 1 << k
        full = c.field(k)
        # Modify the labelling in the codomain by a single row operation.
        shear = c.identity(k) ^ (2 if k > 1 else 0)
        families = [full, [c.compose(k, shear, x) for x in full]]
        if k == 4:
            square = lambda x: c.compose(k, x, x)
            small = [x for x in full if square(square(x)) == x]
            assert set(small) == {0, 33825, 27484, 61309}
            families.append(small)
        for family in families:
            bound, masks, beta = c.sharp(k, family)
            assert bound == (Q(30, 13) if len(family) < n else Q(2*(n-1), n))
            assert max(c.changes(masks, x) for x in c.edges(k)) == beta
            assert {Q(c.changes(masks, t), beta) for t in family if t} == {bound}
    with pytest.raises(ValueError, match="nontrivial"):
        c.family(2, [6, 9])


def test_the_strict_certificate_has_an_orientation():
    tests, signs = c.certificates()
    assert tuple(c.apply(3, c.inverse(3, x), 1) for x in c.SHIFTS) == (5, 7, 3)
    assert {c.changes(signs, x) for x in c.SHIFTS} == {70}
    bad = [c.transpose(3, x) for x in c.SHIFTS]
    assert {c.changes(signs, x) for x in bad} == {62}
    assert sum(c.changes(tests, b) < 6*sum(c.trace(3, b, t) for t in bad)
               for b in range(512)) == 6
    assert c.family(3, c.SHIFTS) == (2, None)
    with pytest.raises(ValueError, match="additive inverses"):
        c.sharp(3, c.SHIFTS)


def test_modulus():
    assert c.threshold(1, Q(1, 8)) == 129
    assert c.threshold(3, Q(1, 2)) == 73
    assert c.threshold(Q(1, 10), 1) == 1
    with pytest.raises(ValueError):
        c.threshold(0, 1)
    with pytest.raises(ValueError):
        c.ruler(2, 0, 1, 0)


def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def test_complex_states_with_exact_binary_halves():
    p = [[1, 0], [0, 0]]
    for q, t2 in [([[0, 0], [0, 1]], 1), ([[.5, -.5j], [.5j, .5]], .5), (p, 0)]:
        assert mm(q, q) == q and q[0][1] == complex(q[1][0]).conjugate()
        assert q[0][0]+q[1][1] == 1
        d = [[p[i][j]-q[i][j] for j in range(2)] for i in range(2)]
        assert d[0][0] == -d[1][1]
        assert d[0][1]*d[1][0] - d[0][0]*d[1][1] == t2
        hs2 = sum((complex(z).conjugate()*z).real for row in d for z in row)
        assert hs2 == 2*t2 and t2 <= hs2 and hs2**2 <= 4*t2
        assert (mm(p, q) != mm(q, p)) == (t2 == .5)


def test_cli_rejections():
    exe = Path(os.environ["CARGO_TARGET_DIR"]) / "release/local-hilbert-controls"
    for cmd in [[str(exe), "unknown"], [str(exe), "grid", "extra"],
                [sys.executable, "-IB", "src/python/reference.py", "match", "2", "15"],
                [sys.executable, "-IB", "src/python/reference.py", "match", "8", "1"]]:
        proc = subprocess.run(cmd, capture_output=True, cwd=ROOT)
        assert proc.returncode == 2 and proc.stderr and not proc.stdout

def test_same_long_totals_can_hide_illegal_short_costs():
    y,z = c.FOUR_OTHERS
    assert c.FOUR_SHIFTS[0] ^ c.FOUR_SHIFTS[1] == c.FOUR_SHIFTS[2]
    assert c.compose(4,y,z)==c.identity(4) and y ^ z == c.identity(4)
    assert [c.four_values(m)[-2:] for m in c.FOUR_SHIFTS]==[(240,1590),(210,1590),(210,1590)]
    assert all(c.four_values(m)[:5]==(0,2,24,0,-2) for m in (y,z))
    assert c.four_values(c.columns(4,[1,0,0,0]))[-2:] == (96,696)

    def wrong(m):
        return c.four_values(m)[-1] + 30*(c.trace(4,m,y)-c.trace(4,m,z))

    assert all(wrong(m)==1590 for m in c.FOUR_SHIFTS)
    assert sum(wrong(m)>696 for m in c.edges(4))==60
    assert wrong(c.columns(4,[5,0,0,0]))==726
    assert Q(55,24)-Q(265,116)==Q(5,696)
