"""Independent arithmetic and finite falsification tests for the common bounds."""
from fractions import Fraction as F
import importlib.util
from itertools import product
from math import e
from pathlib import Path
from subprocess import CompletedProcess

import pytest

source = Path(__file__).resolve().parents[1] / 'src/python/reference.py'
spec = importlib.util.spec_from_file_location('reference', source)
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)


def test_three_exponents_and_zero():
    a, b = F(3,8), F(5,8)
    assert ref.regime(a, b)[1] == 0 and ref.regime(b, a)[1] == 0
    assert ref.regime(a, a)[1] == ref.regime(b, b)[1] == F(2,9)
    tiny = F(1, 10**22)
    assert ref.regime(b-tiny, a)[1] == F(1,3)
    assert ref.regime(b-tiny, a+tiny)[1] == F(2,3)
    assert ref.regime(b+tiny, a+tiny)[1] == 0
    counts = {}
    for x, y in product([F(i,16) for i in range(17)], repeat=2):
        v = ref.regime(x, y)
        counts[v[0]] = 1+counts.get(v[0], 0)
        assert v == ref.regime(y,x) == ref.regime(1-x,1-y)
    assert counts == {'outside':264,'cross corner':2,'diagonal corner':2,'edge':12,'interior':9}


@pytest.mark.parametrize('asymmetric',[True,False])
def test_matching_polynomials(asymmetric):
    for h in (F(1,8), F(1,16), F(1,41), F(1,1000)):
        p, q = ref.changes(h, asymmetric)
        # Compare every coefficient from opposite coordinate systems.
        lower, upper = p.data(), q.data()
        def tile(data, x, y):
            d,k,c = data
            return d+k*(x+y)+c*x*y
        for x,y in product((F(0),F(1,9),F(1,4)), repeat=2):
            assert tile(lower,x,y) == tile(upper,F(1,4)-x,F(1,4)-y)
        for s in (p, q):
            length, a, b, c = s
            # Differentiate W after expanding in z, with no special midpoint formula.
            terms = [(3,a+b+c),(4,-b-2*c),(5,c)]
            for z in [F(i,10) for i in range(11)]:
                value = sum(w*z**i for i,w in terms)
                d = sum(i*w*z**(i-1) for i,w in terms)
                third = sum(i*(i-1)*(i-2)*w*z**(i-3) for i,w in terms)
                assert value >= 0 and 8*length*value+d >= 0 and third <= 16
                if z == F(1,2):
                    assert length**3*value+length**2*d/16 == s.witness()
        assert q.witness() >= h*h/65536
        if asymmetric:
            assert lower[0] == 2*(h**3/256)**3/3
            assert tile(lower,0,F(1,8)) < h**6
        else:
            assert lower == upper == (h**3/256,0,0)


def test_first_cycle_and_noise():
    original = ref.fixture(4,0)
    grid = ref.recover(4,original,0,1)
    for sign in [-1,1]:
        data = ref.fixture(4,sign)
        assert ref.initial(4,data)[1][1] == F(1,16)+F(sign,64)
        changed = ref.recover(4,data,F(1,64),1)
        assert changed.table == grid.table
        assert changed.sigma == 0 and changed.data_error == F(9,64)
    assert ref.recover(4,[x-F(1,8) for x in original],F(1,8),3).table[0][0] == -F(1,8)
    x = F(1,2)
    assert ref.at(grid.table,x,x) == F(3,8)
    assert ref.quadratic(x,x)-3/8 == pytest.approx(1/(96*e), abs=1e-15)
    for row in grid.table:
        assert all(2*b >= a+c for a,b,c in zip(row,row[1:],row[2:]))


def test_later_cycle_and_certificate():
    x = F(1,2)
    for step, residual in ((1,F(1,144)), (2,F(0)), (3,F(0))):
        out = ref.recover(8,ref.fixture(8,0),0,step)
        assert out.sigma == residual
        for i,j in product(range(12),repeat=2):
            u,v = F(i,11),F(j,11)
            a,b = out.interval(u,v)
            assert a <= ref.quadratic(u,v) <= b
            assert abs(ref.quadratic(u,v)-ref.quadratic(1-u,1-v)-float(u+v-1)) < 2e-15
        assert ref.at(out.table,1,x) == ref.at(out.table,x,1) == x
    # Upward rounding even when the exact radius is irrational.
    c = ref.Certificate([[0,0],[0,0]], F(0), F(0), F(1,3))
    _, r = c.interval(x,x)
    assert (r-F(1,10**12))**2 < F(1,3) <= r*r


def test_queries_and_interpolation():
    data = ref.fixture(3,0)
    slopes, residual, n, sites = ref.second_batch(data,0)
    assert slopes == [0,F(1,3),1,F(5,3),2]
    assert residual == [1,F(4,3),1] and n == [4,5,4]
    assert len(set(sites)) == 10 and not set(sites).intersection([F(i,3) for i in range(4)])
    values, cert = ref.two_batch(data,0,[x*x for x in sites])
    assert values[1] == F(1,72) and cert.data_error == F(1,12)
    assert ref.at(cert.table,.5,.5) == F(497,1350)
    _, _, n, sites = ref.second_batch(data,F(1,64))
    assert n == [3,4,3] and len(sites) == 7
    _, c = ref.two_batch(data,F(1,64),[x*x for x in sites])
    assert c.data_error == F(25,192)
    assert ref.second_batch(ref.fixture(8,0),F(1,64))[3] == []
    _, unchanged = ref.two_batch([0,1],0,[F(1,9),F(4,9)])
    assert unchanged.table == [[0,0],[0,1]]


def test_adversarial_design_budget():
    for k in range(1,7):
        for e in (F(0),F(1,127),F(1,8)):
            for signs in product([-1,1],repeat=k+1):
                d = [F(i,k)**2+s*e for i,s in enumerate(signs)]
                _, _, n, points = ref.second_batch(d,e)
                assert k+1+len(points) == sum(n)+1 <= 5*k+1
                assert points == sorted(set(points)) and all((x*k).denominator != 1 for x in points)


@pytest.mark.parametrize('func,args', [
    (ref.regime,(-1,0)),(ref.regime,(0,float('nan'))),(ref.quadratic,(0,1.1)),
    (ref.changes,(0,True)),(ref.changes,(F(1,7),True)),(ref.changes,(F(1,8),1)),
    (ref.recover,(1,[0,1],0,0)),(ref.recover,(1,[0],0,1)),(ref.recover,(1,[0,1],-1,1)),
    (ref.second_batch,([0,1],1)),(ref.second_batch,([0,-9,1],0)),(ref.two_batch,([0,1],0,[])),
    (ref.at,([[0],[1,2]],0,0)),(ref.contacts,(0,1)),(ref.contacts,(F(1,4),True)),
])
def test_reject_bad_inputs(func,args):
    with pytest.raises(ValueError):
        func(*args)


def test_mutated_native_stream_is_rejected(monkeypatch):
    monkeypatch.setattr(ref.subprocess,'run',lambda *a, **kw:CompletedProcess([],0,stdout=b'A\nC\n'))
    with pytest.raises(ValueError,match='record 2'):
        ref.compare('unused', b'A\nB\n')


def test_inverse_search_bracket_and_rejections():
    calls = []
    def oracle(x, y):
        calls.append((x, y))
        return ref.rounded_arm(x, y, 4092, False)
    (lo, hi), t = ref.decode(F(1, 4), F(1, 4092), 10, oracle)
    assert len(calls) == 20 and calls[:2] == [(F(1,8), F(1,4)), (F(1,4), F(3,8))]
    assert t[0] == (F(1,8),F(379,4092),F(809,4092),F(1,8),F(1,4))
    assert t[-1][3:] == (F(383,2048), F(767,4096))
    assert (lo, hi) == (F(1,4)-F(767,4096)-F(1,62), F(1,4)-F(383,2048))
    assert lo <= F(1,16) <= hi
    for x in (0, 1):
        assert ref.decode(x, 0, 3, min)[0] == (x,x)
    assert ref.decode(F(1,2), 0, 0, min) == ((0,F(1,2)),[])
    for args in ((-1,0,1,min),(2,0,1,min),(0,-1,0,min),(0,0,-1,min),
                 (0,0,1,None),(0,0,True,min),(0,0,1,lambda x,y:float('nan'))):
        with pytest.raises(ValueError):
            ref.decode(*args)
    for args in ((0,0,0,False),(1,1,1,True),(0,1,1,1)):
        with pytest.raises(ValueError):
            ref.rounded_arm(*args)


def test_inverse_rounding_and_broken_monotonicity():
    for up in (False, True):
        assert ref.rounded_arm(F(1,16), F(1,16), 256, up) == F(5,256)
        assert ref.rounded_arm(F(1,16), F(1,4), 256, up) == F(1,16)
    for z, den in product([F(j,60) for j in range(16)], (20, 252, 4092, 65532)):
        # Alternate rounding direction between adjacent subintervals.
        def irregular(x, y):
            a, b = (ref.rounded_arm(x, y, den, up) for up in (False, True))
            assert b-a in (0,F(1,den))
            value = ref.quadratic(x,y)
            assert float(a)-2e-16 <= value <= float(b)+2e-16
            return a if int(8192*(y-x)) % 2 else b
        (lo, hi), t = ref.decode(z,F(1,den),9,irregular)
        assert lo <= z*z <= hi
        assert all(a <= z-z*z and b-a == z/2**i for i,(*_,a,b) in enumerate(t,1))
    v = F(2,7)
    assert (ref.upper_root(v)-F(1,10**12))**2 < v <= ref.upper_root(v)**2


def test_fifteen_extra_units():
    # Enumerate the half-unit splits independently, by moving the rank bins.
    for i in range(31):
        u,v = 2+i,62-i  # ranks and probabilities counted in 512ths
        permutation = list(range(512))
        for lo,cut in [(u,32),(v,128)]:
            end = 2*cut-lo
            permutation[lo:end] = permutation[cut:end]+permutation[lo:cut]
        assert sorted(permutation)==list(range(512))
        assert [sum(y<r for y in permutation[:r]) for r in (32,128)] == [u,v]
        assert sum(y<128 for y in permutation[:32])==sum(y<32 for y in permutation[:128])==32
        assert u+v==64 and max(u-2,v-32)>=15
        assert (max(u-2,v-32)==15)==(i==15)
        if i not in (0,15,30):
            continue
        # For both endpoints and the midpoint, compare every prefix with the
        # minimum of the one-cut formulas. The contact family is still infinite.
        occupied = [0]*512
        for x,y in enumerate(permutation,1):
            occupied[y]=1
            count=0
            for z,b in enumerate(occupied,1):
                count+=b
                assert count==min(x,z,u+max(0,x-32)+max(0,z-32),
                                 v+max(0,x-128)+max(0,z-128))


def test_three_prices_by_row_interpolation():
    for k in range(2,33):
        s=F(1,k)
        t=s*s
        b0=t*t
        b1=b0+(t-b0)*(t-b0)/(s-b0)
        b2=(4*s**3-s**4)/3
        assert b0<b1<b2
        assert b1==s**3*(1+2*s)/(1+s+t)
        assert b1-b0==s**3*(1-s)*(1+s)**2/(1+s+t)
        assert b2-b1==s**3*(1-s)**3/(3*(1+s+t))
        if k==4:
            assert (b0,b1,b2)==(F(1,256),F(1,56),F(5,256))
            assert (b1-b0)/(b2-b0)==F(25,28)
        if k==2:
            assert (b0,b1,b2)==(F(1,16),F(1,7),F(7,48))
