"""Exercise the independent finite model with changed assumptions and adversarial inputs."""
from collections import Counter
from fractions import Fraction
import importlib.util
from itertools import permutations, product
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location(
    "finite", Path(__file__).resolve().parents[1]/"src/python/reference.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_record_counts():
    rows = r.controls()
    assert len(rows) == len(set(rows)) == 5116
    assert Counter(row.split(",")[0] for row in rows) == dict(
        pair=1150,line=1150,chain=671,price=252,signs=119,probe=408,heights=502,depths=864)


@pytest.mark.parametrize("p", [2,3,5])
def test_pure_cyclic_window(p):
    for k,a in product(range(8),range(5)):
        assert r.digits(p,a,k) == min(a,k)
        assert r.image(p,a,a,1,k) == min(a,k)


def test_reject_nonpower():
    with pytest.raises(ArithmeticError):
        r.log_count(11,2)
    with pytest.raises(ValueError):
        r.log_count(0,2)


def test_reject_malformed_arrow():
    with pytest.raises(ValueError):
        r.image(2,1,3,2,1)
    with pytest.raises(ValueError):
        r.chain(1,3,2,1,0)


def test_opening_table():
    rows = [r.curve(2,3,1,k,0) for k in range(1,7)]
    assert [x[2] for x in rows] == [2,4,6,8,9,10]
    assert [x[5] for x in rows] == [2,3,4,4,4,4]
    assert [x[8] for x in rows] == [0,1,2,3,3,3]
    assert [x[9] for x in rows] == [0,0,0,1,2,3]
    assert rows[-1][:6] == (3,6,10,3,3,4)


@pytest.mark.parametrize("p,h", [(2,6),(3,3),(5,2)])
def test_disclosure_and_first_separation(p,h):
    for t in range(h):
        for moving in [True,False]:
            for k in range(2*h+2):
                first = r.curve(p,h,t,k,0,moving)
                second = r.curve(p,h,t,k,4,moving)
                halfway = r.curve(p,h,t,k,2,moving)
                assert first[:8] == halfway[:8] == second[:8]
                assert first[-1]+second[-1] == 2*halfway[-1]
                if k <= t:
                    assert first[-1] == second[-1] == 0
                if k == t+1:
                    assert abs(first[-1]-second[-1]) == 4


def test_visibility_depends_on_the_slope():
    for h in range(1,7):
        assert r.image(2,h,h,1,1) == 1
        assert r.image(2,h,h,2,1) == 0
        assert r.image(2,h,h,0,h) == 0
        assert r.image(2,h,h,2**h,h) == 0


@pytest.mark.parametrize("move",[True,False])
def test_boundary_equal_delay(move):
    for t,k in product(range(1,5),range(11)):
        a = r.curve(2,t,t,k,0,move)[-1]
        b = r.curve(2,t,t,k,4,move)[-1]
        assert a == b
        if not move:
            assert b == 0


def test_reject_invalid_part():
    for h,t,k,x in [(3,4,1,2),(0,0,0,0),(2,1,-1,0),(3,1,5,5)]:
        with pytest.raises(ValueError):
            r.curve(2,h,t,k,x)


@pytest.mark.parametrize("p,h",[(2,5),(3,3)])
def test_transport_and_extreme_errors(p,h):
    for t in range(h+1):
        for paired,expected in [(True,2*(h-t)),(False,h-t)]:
            error = 0
            previous = 0
            for k in range(2*h+1):
                row = r.curve(p,h,t,k,0,paired)
                gap = row[8]-row[9]
                error += abs(gap-previous)
                previous = gap
            assert error == expected


def test_chain_selection():
    rows = list(r.chain_rows())
    assert Counter(row[-1] for row in rows) == {0:592,1:79}
    same = r.chain(3,3,3,0,0)
    assert same == (3,0,0,3,3,3,3,3,0,1)
    assert any(row[-1]==0 and row[-3]<row[-2] for row in rows)


def test_all_small_chains():
    for row in r.chain_rows():
        _,a,b,c,t,u,price,c2,c3,j,total,lo,hi,e1,e2,branch = row
        assert (price,c2,c3,j,total)==(a+t+u,t,u,c-u,max(c-u-t,0))
        assert e1 == j
        assert e2 == 2*(min(c,t+u)-min(c,max(t,u)))
        assert 2*(hi-lo)<=price
        assert 3*[e1,e2][branch] <= 2*price


def test_reject_infeasible_margins():
    with pytest.raises(ValueError):
        r.best_flow([2],[1],[{0:3}])
    with pytest.raises(ValueError):
        r.best_flow([1,1],[1,1],[{0:3},{0:4}])


def test_reassign_an_early_choice():
    assert r.best_flow([1,1],[1,1],[{0:4,1:3},{0:3,1:0}]) == 6


def test_flow_by_exhaustive_matching():
    weights = [[2,4,-1],[4,1,0],[0,1,7]]
    for v in product([1,2],repeat=3):
        slots = [j for j,x in enumerate(v) for _ in range(x)]
        brute = max(sum(weights[i][j] for i,j in zip(slots,c))
                    for c in set(permutations(slots)))
        assert r.best_flow(v,v,[dict(enumerate(row)) for row in weights]) == brute


def test_price_envelopes():
    assert [r.supported(3,1,4,i) for i in range(3)] == [
        (24,72,80),(24,70,77),(24,68,74)]
    for row in r.table_rows():
        _,pair,h,t,d,part,den,paid,bound=row
        assert 0 <= paid <= bound
        if pair:
            assert bound == ((den//d+den//(d-1))*(h+t)
                             + h*(part*(d-1)+(2-part)*d))
        else:
            assert bound == 2*h*(den//d)+t*part*(d-1)


def test_conditional_mass():
    rest = Fraction(1)
    for w in [Fraction(1,10),Fraction(1,20),Fraction(1,100)]:
        t=w/rest
        assert rest*t == w
        rest *= 1-t
    assert rest == Fraction(84,100)


def test_disjoint_trimming():
    for K in (0,1,2):
        last=0
        for h in (4,16,64,256):
            signal = [int(h<k<=2*h)-int(K<k<=K+h) for k in range(1,2*h+1)]
            trim = sum(abs(x) for x in signal[:2*last])
            kept = sum(abs(x) for x in signal[2*last:])
            assert trim+kept == 2*(h-K)
            assert trim+2*h-kept <= 2*(K+2*last)
            last=h


def test_two_dial_shear():
    for K in range(5):
        for h in range(K+1,7):
            q=2**h
            s=2**K
            assert q*s+(q-s)*q==q*q
            assert (q-s) % (2**K) == 0
            assert (q-s) % (2**(K+1)) != 0


def test_sign_moments():
    for _,n,a,b,f,s,g in r.sign_rows():
        assert s == (a+4*b)*(2**n)
        assert g == (3*(a+4*b)**2-2*(a+16*b))*(2**n)
        assert f*f*3*n >= ((a+2*b)*2**n)**2


def test_pointwise_sign_estimator_loss():
    for z in product([-1,Fraction(-1,2),0,Fraction(1,2),1],repeat=3):
        for signs in product([-1,1],repeat=3):
            y=sum(x*t for x,t in zip(z,signs))
            pred=[(1 if y>=0 else -1)*t for t in signs]
            assert sum(abs(x-t) for x,t in zip(z,pred)) == 3-abs(y)


@pytest.mark.parametrize("k,den", [(1,0),(2,8),(3,6),(4,8),(5,20),(6,0)])
def test_probability_gaps(k,den):
    a,b = r.probe(3,1,k,0),r.probe(3,1,k,4)
    d = Fraction(1,den) if den else Fraction(0)
    assert a[0]-b[0] == d
    assert a[1]-b[1] == d/16
    assert all(x[1] == Fraction(1,2)+x[0]/16 for x in (a,b))


@pytest.mark.parametrize("h,t,k,frac", [(2,2,3,0),(2,1,0,1),(3,2,5,6)])
def test_probe_outside_family(h,t,k,frac):
    with pytest.raises(ValueError):
        r.probe(h,t,k,frac)


def test_peak_uniqueness_and_zero_delay_ties():
    for _,h,t,k,*row in r.probe_rows():
        keep = Fraction(*row[4:6])
        assert keep == Fraction(*row[12:14])
        assert (keep == 1) == (k == h or t == 0 and k < h)
        assert (keep == 0) == (k <= t or k >= 2*h)


def test_general_channel_and_adversarial_mixing():
    for h in range(1,7):
        for t in range(h):
            for k in range(1,2*h+4):
                high = r.probe(h,t,h,0)[0]
                late = r.probe(h,t,k,4)[0]
                keep = (r.probe(h,t,k,0)[0]-late)/high
                for b,c in [(0,1),(Fraction(1,2),Fraction(1,16)),
                            (Fraction(1,5),Fraction(4,5)),
                            (Fraction(1,100),Fraction(1,50))]:
                    mass = b*(1-keep)+c*late
                    assert 0 <= mass <= 1-keep
                    for part in (0,1,2,3,4):
                        expected = b+c*r.probe(h,t,k,part)[0]
                        at_h = b+c*r.probe(h,t,h,part)[0]
                        assert expected == at_h*keep+mass


def test_det_singular_and_swapped():
    assert r.determinant([[2,2],[1,4]]) == 6
    assert r.determinant([[2,2],[1,1]]) == 0
    assert r.determinant([[0,1],[1,4]]) == -1


def test_knots_preserve_every_fraction():
    for hs in ([3,5],[2,5,8],[4,5,6,7]):
        for t in range(min(hs)):
            knots = sorted({t,*hs,*(h+t for h in hs),*(2*h for h in hs)}-{0})
            for a,d in zip(knots,knots[1:]):
                for k in range(a+1,d):
                    weight = Fraction(a*(d-k),k*(d-a))
                    for h,part in product(hs,range(5)):
                        for channel in range(2):
                            def reading(j):
                                return r.probe(h,t,j,part)[channel]
                            assert reading(k) == weight*reading(a)+(1-weight)*reading(d)


def test_best_linear_moment_constant():
    from math import comb
    for _,n,a,b,first,*_ in r.sign_rows():
        const = Fraction(comb(n-1,(n-1)//2),2**(n-1))
        assert Fraction(first,2**n) >= (a+2*b)*const
        if a == n or b == n:
            assert Fraction(first,2**n) == (a+2*b)*const


@pytest.mark.parametrize("t,a,joint,graphs", [
    (0,1,True,True),(1,2,False,False),(1,3,True,False),
    (1,16,True,False),(1,17,True,True),(2,4,False,False)])
def test_threshold_equality(t,a,joint,graphs):
    for channel,extra in enumerate((joint,graphs)):
        keys = r.depth_settings(36,80,t,a,channel)
        assert 36 in keys and 80 in keys
        assert (72 in keys) == extra
        assert (37 in keys) == (t==1)


def test_supporting_planes_exclude_edge_interiors():
    tetrahedron = {(0,0,0,1),(1,0,0,1),(0,1,0,1),(0,0,1,1)}
    additions = {(1,0,0,2),(1,1,1,4),(1,1,0,3),(1,1,0,2)}
    assert r.exposed(tetrahedron|additions) == tetrahedron


@pytest.mark.parametrize("p,top", [(2,4),(3,3),(5,2)])
def test_loop_subtraction_and_graph(p,top):
    for h in range(1,top+1):
        for t in range(h+1):
            for k in range(1,2*h+1):
                j = max(0,k-h)
                x = r.image(p,k,k,p**t,k)
                y = r.image(p,j,j,p**t,j)
                block = r.image(p,h,h+t,p**t,k)
                assert x-y == block
                half = Fraction(1,2)
                now = half+Fraction(x,8*k)
                past = half+Fraction(y,8*j) if j else half
                for weight in (Fraction(1,8),Fraction(1,4),Fraction(3,8)):
                    first,second = weight/2,weight*j/(2*k)
                    simulated = first*now+second*(1-past)+(1-first-second)*half
                    assert simulated == half+weight*block/(16*k)


def test_single_joint_bit_threshold():
    for numerator in range(1,32):
        w = Fraction(numerator,64)
        p0,p1 = Fraction(1,2),Fraction(1,2)+1/(8*w)
        assert (p1 <= 1) == (numerator >= 16)
        for early in (Fraction(0),Fraction(1,3),Fraction(1)):
            d = Fraction(2,3)
            src = w*early*d
            assert p0*(1-src)+p1*src == Fraction(1,2)+early*d/8
