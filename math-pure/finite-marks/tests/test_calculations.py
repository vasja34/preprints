"""Numerical examples, sharp boundary cases and broken hypotheses."""
from fractions import Fraction as Q
import importlib.util
from itertools import product
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location("reading",Path(__file__).resolve().parents[1]/"src/python/reference.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_exact_controls():
    rows=r.controls()
    assert len(rows)==len(set(rows))==4767
    assert "meter 0 0 1/2" in rows
    assert "meter 3 19 5/8" in rows
    assert "gain 8 8 1/32" in rows
    assert "gain 8 16 1/16" in rows
    assert "restart 6 3 1/64 4/3" in rows
    assert "restart 8 0 1 1" in rows


def test_tail_and_inverse():
    for n in range(7):
        for word in product(range(3),repeat=n):
            assert 0<r.meter(word)<1
            first=2**n
            value=r.meter(word)*2*first
            assert value==1+sum(d*2**(n-1-i) for i,d in enumerate(word))
    with pytest.raises(ValueError):
        r.meter([3])


def test_scaled_piece_and_survival():
    assert r.hat(2,Q(1))==[(1,1,Q(1,64),4096)]
    assert [e[1] for e in r.hat(2,Q(3,2))]==[Q(1,2)]*2
    assert r.transmitted(Q(1,64),4096,[Q(1,4)])==(32,24,24)
    assert r.transmitted(Q(1,128),4096,[Q(1,4)])==(16,12,12)
    assert r.transmitted(Q(1,128),8192,[Q(1,4)])==(32,24,24)
    assert r.transmitted(Q(1,64),4096,[Q(1,8)]*2)[1]>24
    with pytest.raises(ValueError):
        r.transmitted(Q(1,64),4096,[Q(1,4),Q(1,1024)])
    with pytest.raises(ValueError):
        r.hat(1,-1)


def test_geometric_masses():
    for L in range(1,31):
        used=sum(a*Q(1,2**(a+3)) for a in range(1,L+1))
        assert 2*(Q(1,4)-used)==Q(L+2,2**(L+2))
        sites=sum((n+1)*(L-n+1) for n in range(1,L+1))
        assert sites==L*(L+1)*(L+5)//6
        pre=sum((n+1)*Q(1,2**(2*n+j+4)) for n in range(1,L+1) for j in range(L-n+1))
        assert 0<2*(Q(7,72)-pre)<=Q(3,8*2**L)


def test_local_stops_and_partition():
    assert r.columns((0,1,1,1))==[0,1,1,1,1,1,1]
    assert r.columns((0,0,1,1))==[6,1,1,1,1,1,1]
    assert r.columns((1,0,0,0))==[0]*7
    assert r.partition((0,0,0,0))==0
    assert r.partition((4,4,4))==Q(2,3)
    assert r.partition((3,3,3,3))==Q(1,2)
    assert r.partition((3,1,1,1))==Q(1,4)
    with pytest.raises(ValueError):
        r.partition((6,5,2))
    with pytest.raises(ValueError):
        r.wait_cost(Q(0),3)


def test_exclusion_needs_separated_centres():
    assert r.patch(Q(5,6))==[Q(1,2),1]
    assert r.patch(Q(-1,2))==[1,1]
    for tick in range(-600,601):
        a,b=r.patch(Q(tick,100))
        assert max(a,b)==1
    with pytest.raises(ValueError):
        r.patch(7)
