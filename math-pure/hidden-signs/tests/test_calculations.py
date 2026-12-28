"""Exact finite checks on the preparation and the classical response."""
from collections import Counter
from fractions import Fraction as Q
import importlib.util
from pathlib import Path
from itertools import product
import pytest

spec=importlib.util.spec_from_file_location("net",Path(__file__).resolve().parents[1]/"src/python/reference.py")
r=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_all_boards():
    trial=[r.trial(k) for k in range(512)]
    assert [max(x) for x in zip(*trial)]==[72,24,24]
    assert trial[0]==(0,0,0)
    assert trial[448]==(72,24,24)
    assert trial[292]==(72,24,-24)


def test_all_mask_translations():
    for m in range(2,9):
        matches=[[q for q in range(2**m) if q.bit_count()%2==d] for d in range(2)]
        for p in range(2**m):
            assert r.masks(m,p)==matches[p.bit_count()%2]


def test_two_row_impossibility():
    legal={r.differences(row) for row in product(range(3),repeat=4)}
    assert len(legal)==12
    pairs=[(a,b) for a in legal for b in legal if a[0]!=b[0] and a[1:]==b[1:]]
    assert min(sum(a[1:]) for a,_ in pairs)==2


def test_three_row_realization():
    draws=list(r.square())
    assert len(draws)==48 and draws[0]==(1,5,5,5)
    for j in range(4):
        assert Counter(r[j] for r in draws)=={q:12 for q in range(8) if q.bit_count()%2==(j==0)}


def test_square_lift():
    fails=[r.sign_errors(k) for k in range(16)]
    assert min(map(sum,fails))==1
    best=[a for a in fails if sum(a)==1]
    assert [Q(sum(col),len(best)) for col in zip(*best)]==[Q(1,4)]*4
    assert Q(2,64)/4==Q(1,128)


def test_sharpness():
    for m in range(1,5):
        f,g=r.applied(m)
        assert all(3*y==3**m*(3*x-1) for x,y in zip(f,g))
        assert Q(sum(a*b for a,b in zip(f,g)),36**m)==Q(8,9)*Q(3,4)**m


def test_width_brackets():
    for m in range(2,90):
        b,a,u=r.bounds(m)
        next_gap=r.bounds(m+1)[2]+Q(3,4)**(m+1)/100
        assert next_gap<b<u
        if m>=4:
            assert next_gap<a<u
    for den,lo,hi in [(20,8,8),(100,13,14),(1000,21,22),(10**6,45,46)]:
        assert next(i for i in range(2,60) if r.bounds(i)[0]<=Q(1,den))==lo
        assert next(i for i in range(2,60) if r.bounds(i)[2]<Q(1,den))==hi


def test_failed_inputs():
    for fn,args in [(r.bounds,(1,)),(r.masks,(4,16)),(r.trial,(-1,)),(r.applied,(0,))]:
        with pytest.raises(ValueError):
            fn(*args)
