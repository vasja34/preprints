"""Checks with a second inverse, direct energies and independent probability inputs."""
import csv
from decimal import Decimal
from fractions import Fraction as F
from itertools import product
from math import asin, erf, isclose, isfinite, pi, sqrt
from pathlib import Path
from subprocess import run
import sys
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import certificates as cert
import reference as ref
import reconstruction as energy_route


def invert(matrix):
    """Gauss–Jordan with rational entries. No use of the negative rows."""
    n = len(matrix)
    m = [[*map(F, row), *(F(i == j) for j in range(n))] for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(k for k in range(j, n) if m[k][j])
        m[k], m[j] = m[j], m[k]
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(n):
            if i != j:
                m[i] = [a - m[i][j]*b for a, b in zip(m[i], m[j], strict=True)]
    assert [r[:n] for r in m] == cert.identity(n)
    return [r[n:] for r in m]


def trace_product(m, n):
    return sum(x*n[j][i] for i, r in enumerate(m) for j, x in enumerate(r))


def quadratic(row, G):
    return sum(u*v*G[i][j] for i, u in enumerate(row) for j, v in enumerate(row))


@pytest.mark.parametrize("g", range(1, 5))
def test_integer_witness_and_both_scales(g):
    rows = cert.inputs()[g]
    d = g*(g+1)
    assert len(rows) == d+1
    D, num, den, raw, unit = cert.certify(g, rows)
    assert len(D) == d and len(num) == d+1 and den > 0
    proof = ROOT/f"src/lean/SymplecticTomography/Design{g}.lean"
    assert proof.read_text() == cert.lean_text(g, rows)
    with (ROOT/"visualizations/units.csv").open() as file:
        caps = list(csv.DictReader(file))[g-1]
    length = [sum(x*x for x in u) for u in rows]
    omega = [[sum(u[k]*v[g+k]-u[g+k]*v[k] for k in range(g)) for v in rows] for u in rows]
    inner = [[sum(x*y for x, y in zip(u, v, strict=True)) for u in rows] for v in rows]
    samples = [ref.example(g, k, exact=True) for k in range(4)]
    for mode, weights, (a, b, c) in (("integer", [1]*(d+1), raw), ("unit", length, unit)):
        def scale(m):
            return [[F(x*x, weights[i]*weights[j]) for j, x in enumerate(r)]
                    for i, r in enumerate(m)]

        M, N = scale(omega), scale(inner)
        H = invert(M)
        assert H == [[F(x*weights[i]*weights[j], den) for j, x in enumerate(r)]
                     for i, r in enumerate(num)]
        U = [[x*w for x, w in zip(r, weights, strict=True)] for r in D]
        negative = cert.mul(cert.mul(U, M), cert.transpose(U))
        for i, r in enumerate(negative):
            assert all(x < 0 if j == i else x == 0 for j, x in enumerate(r))
        rho = -g - trace_product(H, N)
        assert rho >= 0
        squares = (trace_product(cert.mul(H, H), N)*10**12,
                   sum(x*x for r in H for x in r)*10**24, rho*b)
        for k, q in zip((a, b, c), squares, strict=True):
            assert q >= 0 and (k == 0 or (k-1)**2 < q) and q <= k*k
        bound = F(a+c, 10**6)
        assert F(Decimal(caps[mode])) == bound
        for G, L in product(samples, repeat=2):
            diff = [[x-y for x, y in zip(u, v, strict=True)] for u, v in zip(G, L, strict=True)]
            norm = sum(x*x for r in diff for x in r)
            energy = sum((quadratic(u, diff)/w)**2 for u, w in zip(rows, weights, strict=True))
            assert norm <= bound**2 * energy


def test_defective_witnesses():
    for rows in ([], [[1, 0], [0, 1], [1, 0]], [[1, 0], [0, 1], [0, 0]],
                 [[1, 0], [0, 1], [True, 1]], [[1, 0], [0, 1], [1]]):
        with pytest.raises((AssertionError, ZeroDivisionError)):
            cert.certify(1, rows)
    assert [cert.ceilroot(q) for q in (F(0), F(4), F(401, 100), F(1, 17))] == [0, 2, 3, 1]
    proc = run([sys.executable, "-IBO", ROOT/"src/python/certificates.py"], capture_output=True)
    assert proc.returncode and b"Assertions must be enabled" in proc.stderr


@pytest.mark.parametrize("a", [F(1, 2), F(1), F(2), F(3), F(4)])
def test_pair_stretch(a):
    for b in (-2, -1, 0, 1, 2):
        G = [[a*a, F(b)], [F(b), (1+b*b)/(a*a)]]
        ref.check_symplectic(G)
        assert ref.exact_decode(ref.exact_readings(G)) == G
        tail = (1-erf(1/(float(a)*sqrt(2))))/2
        shared = .25 + asin(b/sqrt(1+b*b))/(2*pi)
        data = ref.Readings((tail,), ((),), ((shared,),))
        actual = ref.raw_decode(data)
        assert ref.distance(G, actual) < 1e-11
        normalized = ref.angles_only(data)
        assert ref.distance(normalized, [[1, b], [b, 1+b*b]]) < 1e-11
        extra = (.25+asin((a*a+b)/sqrt(1+(a*a+b)**2))/(2*pi),)
        assert isclose(next(ref.sum_meets(G)), extra[0], abs_tol=1e-13)
        assert ref.distance(ref.restore(normalized, data.across, extra), G) < 1e-10


def test_full_cross_block_and_signs():
    for s, u in product((-1, 1), (-2, -1, 1, 2)):
        vectors = [[1, 0, 0, 0], [0, 1, 0, 0], [s, 1, 1, 0], [1, u, 0, 1]]
        G = cert.mul(vectors, cert.transpose(vectors))
        data = ref.exact_readings(G)
        assert data.count() == 6
        assert data.across[0] == (ref.Cosine(s, F(1, 3)),)
        assert data.across[1] == (ref.Cosine(1, F(1, 2+u*u)), ref.Cosine(1 if u>0 else -1, F(u*u, 2+u*u)))
        assert ref.exact_decode(data) == G
        assert G[2][3] == s+u


def test_zero_prefix_with_nonempty_tail():
    # A nonempty copied tail in the first column with zero *measured* step.
    # Its full missing length has irrational square root, even for a rational G.
    G = [[1, 0, 0, 1], [0, 1, 1, 0], [0, 1, 2, 0], [1, 0, 0, 2]]
    data = ref.exact_readings(G)
    assert data.across[0] == (ref.Cosine(0, F(0)),)
    assert ref.exact_decode(data) == G
    assert ref.distance(ref.raw_decode(ref.raw_readings(G)), G) < 1e-12


def test_non_diagonal_A():
    A = [[2, -1, 1], [-1, 3, 0], [1, 0, 5]]
    S = [[-2, 1, 1], [1, 0, -1], [1, -1, 3]]
    leading = list(ref.leading_inverses(A))
    for j, inv in enumerate(leading, 1):
        assert inv == invert([r[:j] for r in A[:j]])
    G = ref.assemble(A, S, invert(A))
    ref.check_symplectic(G)
    assert ref.exact_decode(ref.exact_readings(G)) == G
    with pytest.raises(AssertionError):
        ref.check_symplectic([[1, 0], [0, 2]])


def test_image_boundary():
    A = [[1, 0], [0, 1]]
    assert ref.decode(A, [([0], 1), ([3, 0], F(1,25))])[3][3] == F(25,16)
    # Some compatible columns yield irrational entries. Do not report these as outside.
    with pytest.raises(ref.NeedsRadicals):
        ref.decode(A, [([0], 1), ([3, 3], F(1,25))])
    for x, y in ((3, 4), (4, 4), (-4, 3), (5, 0)):
        with pytest.raises(ref.OutsideImage, match="ellipsoid"):
            ref.decode(A, [([0], 1), ([x, y], F(1,25))])
    with pytest.raises(ref.OutsideImage):
        ref.decode(A, [([1], 1), ([0, 0], 1)])
    for B in ([[1, 1], [1, 1]], [[1, 2], [2, 1]], [[1, 0], [1, 1]], [[0]]):
        with pytest.raises(ref.OutsideImage):
            list(ref.leading_inverses(B))


def test_malformed_data():
    for args in [(0, 1), (1, 0), (-1, -1), (2, F(1,2)), (1.0, F(1,2)), (1, .5), (True, F(1,2))]:
        with pytest.raises(ref.OutsideImage):
            ref.Cosine(*args)
    for args in [((), (), ()), ((1,), ((),), ((),)), ((1, 2), ((1,),), ())]:
        with pytest.raises(ValueError):
            ref.Readings(*args)
    with pytest.raises(ref.OutsideImage):
        ref.exact_decode(ref.Readings((0,), ((),), ((ref.Cosine(0,0),),)))
    with pytest.raises(ref.NeedsRadicals):
        ref.exact_sqrt(F(2))
    for v in (0., .5, .6, -.1, float("nan"), float("inf")):
        with pytest.raises(ref.OutsideImage):
            ref.raw_decode(ref.Readings((v,), ((),), ((.2,),)))
        with pytest.raises(ref.OutsideImage):
            ref.raw_decode(ref.Readings((.1,), ((),), ((v,),)))
    with pytest.raises(ArithmeticError):
        ref.raw_decode(ref.Readings((1e-50,), ((),), ((.2,),)))
    with pytest.raises(ArithmeticError):
        ref.distance([[0, 3]], [[0, float("nan")]])
    for extra in [(), (.5,), (.01,), (.125,)]:
        with pytest.raises(ref.OutsideImage):
            ref.restore([[1, 0], [0, 1]], ((.125,),), extra)
@pytest.mark.parametrize("k,final,fixed", [
    (2, 7, [1, 10, 23, 10, 34, 75, 2]),
    (0, 3, [1, 6, 19, 6, 46, 95, 6]),
])
def test_tilted_runs(k, final, fixed):
    # The observer does not receive G, a roster of possibilities or the other run.
    G = [[1, 1, k-1, 1], [1, 2, k-2, 3], [k-1, k-2, 4, k-4], [1, 3, k-4, 6]]
    assert energy_route.hidden_example(k) == G
    ref.check_symplectic(G)
    expected = [(1,0,0,0), (0,1,0,0), (1,1,0,0), (0,0,1,0), (0,0,0,1), (1,0,0,1)]
    prefix = [1,2,5,4,6,9]
    assert energy_route.labels(2) == expected
    trace = []
    trees = energy_route.candidates(2, prefix, trace)
    assert trace == [(2, (), 4, (3,-1)), (1, (-1,), 1, (1,-1)), (1, (3,), -7, ())]
    assert len(trees) == 2 and G in trees
    assert {table[0][2] for table in trees} == {-1,1}
    direction = energy_route.separator(trees)
    assert direction == (1,0,1,0)
    assert {quadratic(direction,t) for t in trees} == {3,7}
    paid = []
    def ask(v):
        paid.append(v)
        return quadratic(v, G)
    assert energy_route.reconstruct(2, ask) == G
    assert paid == expected+[direction]
    assert [quadratic(v,G) for v in paid] == prefix+[final]
    # Start afresh. Supply only the two positive cuts and the four joint ranks.
    data = ref.Readings(((1-erf(1/sqrt(2)))/2, (1-erf(.5))/2),
                        ((), (3/8,)), ((1/3 if k == 2 else 1/6,), (.25+asin(1/sqrt(6))/(2*pi), 5/12)))
    assert data.count() == 6
    decoded = ref.raw_decode(data)
    assert ref.distance(decoded, G) < 1e-11
    assert abs(quadratic(direction, decoded)-final) < 1e-11
    assert ref.exact_decode(ref.exact_readings(G)) == G
    rows = cert.inputs()[2]
    assert [quadratic(v,G) for v in rows] == fixed
    assert [sum(x*x for x in v) for v in rows] == [1,6,10,6,6,10,6]


@pytest.mark.parametrize("g", [1, 2, 3])
def test_all_signs_energy_fibre(g):
    tables = []
    for signs in product((1,-1), repeat=g):
        # Independent two by two blocks [[1,sign],[sign,2]] after pairing.
        G = [[int(i==j) * (1+(i>=g)) + (signs[i%g] if abs(i-j)==g else 0)
              for j in range(2*g)] for i in range(2*g)]
        tables.append(G)
    labels = energy_route.labels(g)
    replies = [quadratic(v,tables[0]) for v in labels]
    survivors = energy_route.candidates(g,replies)
    assert len(survivors) == 2**g and all(G in survivors for G in tables)
    extra = energy_route.separator(survivors)
    assert all(type(x) is int for x in extra)
    assert len({quadratic(extra,G) for G in tables}) == len(tables)
    for G in tables:
        calls = []
        def ask(v):
            calls.append(v)
            return quadratic(v,G)
        assert energy_route.reconstruct(g,ask)==G
        assert calls == labels+[extra]


def test_repeated_roots_and_bad_data():
    calls = []
    def singleton(v):
        calls.append(v)
        return sum(a*a for a in v)
    assert energy_route.reconstruct(2,singleton) == cert.identity(4)
    assert len(calls) == 6
    assert energy_route.candidates(1,[F(1,2),F(5,2)]) == [
        [[F(1,2),F(1,2)],[F(1,2),F(5,2)]],
        [[F(1,2),-F(1,2)],[-F(1,2),F(5,2)]]]
    with pytest.raises(ref.OutsideImage):
        energy_route.candidates(1, [1, F(1,2)])
    with pytest.raises(ref.OutsideImage):
        energy_route.candidates(2, [1,1,4,1,1,2])
    with pytest.raises(ref.NeedsRadicals):
        energy_route.candidates(1,[1,3])
    with pytest.raises(ref.NeedsRadicals):
        # One branch has rational columns. Its companion needs sqrt(8).
        energy_route.candidates(2,[1,2,5,11,6,9])
    with pytest.raises(ref.OutsideImage):
        replies = iter([1,2,4])
        energy_route.reconstruct(1,lambda label: next(replies))
    for bad in [[], [1], [1,2,3], [1.,2], [1, True]]:
        with pytest.raises(ValueError):
            energy_route.candidates(1,bad)
