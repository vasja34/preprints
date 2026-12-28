"""Check full counts, changed weights, an invalid branch and exact interpolation."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from collections import Counter
import pytest

calc = run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


def test_qp_inputs():
    u=list(calc["subspaces"]())
    assert Counter(d for d,_ in u)==dict(enumerate([1,341,5797,5797,341,1]))
    assert all(v.bit_count()==4**i-1 for i,v in u)
    hist=[calc["histogram"](i,u) for i in range(18)]
    assert hist[0]==hist[1] and all(h==hist[2] for h in hist[3:])
    assert hist[0]!=hist[2]
    assert sum(h.total() for h in hist)==221004
    assert sum(len(h) for h in hist)==1404


def test_weights():
    h=calc["histogram"](2,list(calc["subspaces"]()))
    for j in range(3):
        assert all(sum(m)+m[j]<=2*s for s,*m in h)
    assert any(5*sum(m)>8*s for s,*m in h)
    assert any(sum(m)+m[3]>2*s for s,*m in h)


def test_intervals():
    b=calc["bounds"]
    assert b(5,13)==(F(77,200),F(2,5),F(54,65))
    assert b(2,5)==(F(2,5),F(5,12),F(24,25))
    for j in range(2,31):
        assert b(j,2*j+2)[0]==F(j,2*j+2)
    for d,u in [(False,2),(5,16),(0,0),(1,1),(1,2.0)]:
        with pytest.raises(ValueError):
            b(d,u)
    for k in (18,-1,None,True):
        with pytest.raises(ValueError):
            calc["image_columns"](k)
