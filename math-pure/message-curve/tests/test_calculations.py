"""Contact and inversion are distinct comparisons."""
from itertools import product
from pathlib import Path
from runpy import run_path
import pytest

r=run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


def test_budget():
    for w in product(range(5),repeat=4):
        a,b=[r["polygon"](i,w) for i in range(2)]
        assert a[4]==b[4]==2*sum(w)
        assert r["energy64"](a,0)==r["energy64"](b,0)
    with pytest.raises(ValueError):r["polygon"](0,[-1,1,2,3])
    with pytest.raises(ValueError):r["energy64"]([0]*5,-1)


def test_fixed_comparison():
    a,b=[r["polygon"](i,[2,2,4,2]) for i in range(2)]
    assert a==[0,8,12,16,20]
    assert b==[0,6,12,18,20]
    assert [r["energy64"](p,24)//64 for p in [a,b]]==[250,248]
    assert r["contact"](0)==250*36<r["contact"](1)==760*12
    for p,n in [(a,1),(b,0)]:
        u,v,w=[r["energy64"](p,k) for k in [26,28,30]]
        assert u-2*v+w==16*(4+n)


def test_group():
    for k in (3,4):
        noncommuting,c=r["group_tables"](k)
        assert noncommuting==6*k
        q=2*k
        for j in range(1,4):
            assert r["joint_common"](c[j+5],c[4])==(q**3,q)
            assert r["joint_common"](c[j],c[5])==(q**2,1)


def test_three_points():
    for x in range(31):
        assert 4*(2+x**3)**2-3*(1+x*x)**3-12==(x-1)**4*(x*x+4*x+1)
