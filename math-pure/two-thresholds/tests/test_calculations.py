"""Check the six contexts, both arithmetic boundaries and the scalar price."""
from fractions import Fraction as F
from collections import Counter
from math import erfc, sqrt
from pathlib import Path
from runpy import run_path
import pytest

ref=run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


def test_complete_distribution():
    sizes,law=ref["measurements"]()
    assert sizes == {0:4, 2:9, 6:3}
    assert all(v=={0:8,1:2,2:2,4:2,7:2} for v in law[:3])
    assert all(v=={0:10,3:2,5:2,6:2} for v in law[3:])


def test_cut_regions():
    zone=ref["zone"]
    assert Counter(zone(r,s) for r in range(253) for s in range(253-r))=={0:3192,1:960,2:27979}
    for a,b in [(180,0),(196,56),(0,180),(56,196)]:
        assert zone(a,b)==2
    assert zone(189,31)==1 and zone(189,32)==2


def test_splittings():
    matrix=ref["seven"]()
    dual=ref["perpendicular"](matrix)
    for col in zip(*matrix,strict=True):
        for other in zip(*dual,strict=True):
            assert sum(a*b for a,b in zip(col,other,strict=True))==0
    assert ref["rank"](matrix,2)==ref["rank"](dual,2)==56
    assert ref["reads"](matrix,2,2,2)==(20,28)
    assert ref["reads"](dual,2,2,2)==(0,48)


def test_corner_mask():
    choices=[w for w in range(512) if w.bit_count()==5]
    assert len(choices)==126
    for i in range(3):
        for j in range(3):
            hits=sum(2+sum((w>>(3*j+a))&1 for a in range(3) if a!=i) for w in choices)
            assert F(hits,len(choices))==F(28,9)


def test_odd_square_contrast():
    square=ref["square"]()
    for p in ref["FIELDS"]:
        for i in range(6):
            dims=[ref["joint"](square,i,w,p) for w in range(8)]
            if p!=2:
                assert sum(dims)==4
            else:
                assert min(dims)==max(dims)>0


def test_price_integral():
    price=ref["prices"]
    assert price(.75,0)[1]==0
    assert abs(price(.9,0)[1]-.02419773816)<1e-10
    for w in (7/9,.8,.9,1.0):
        step=1/15000
        area=0
        for i in range(-15000,15000):
            t=.5*erfc((i+.5)*step/sqrt(2))
            f=.5*w*t if t<=.5 else .25-.5*(1-w)*(1-t)
            area+=max(0,f-(.25-2/9*max(.75-t,0)))
        assert abs(2*step*area-price(w,0)[1])<1e-8
        assert price(w,0)==price(0,w)


def test_all_levels():
    for k in range(196,253):
        w=F(k,252)
        a,b=9*w-4,9*w-5
        p,q=F(3,2)/a,1-1/b
        assert p*a/8==F(3,16) and (1-q)*b/4==F(1,4)
        for t in [0,p/2,p,(p+q)/2,q,(q+1)/2,F(1)]:
            t=F(t)
            z=min(t,p)*w/2+max(0,min(t,q)-p)*F(2,9)+max(0,t-q)*(1-w)/2
            assert z==ref["common"](w,t)


def test_limits():
    for name,args in [("card",(-1,)),("rank",([[1]],9)),("prices",(.9,.2)),("common",(F(1,2),F(1,2))),("zone",(240,20))]:
        with pytest.raises(ValueError):
            ref[name](*args)
