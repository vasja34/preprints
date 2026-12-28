"""Compare all small instances and deliberately change one hypothesis at a time."""
import importlib.util
from pathlib import Path
from itertools import product
import pytest

spec = importlib.util.spec_from_file_location(
    "reading", Path(__file__).resolve().parents[1]/"src/python/reference.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_exact_record():
    rows = r.controls()
    assert len(rows) == len(set(rows)) == 2779
    assert "table 0 0 0 1 2 2 1 1 0 1 0 -1 0 4" in rows
    assert "flash 12 2 3 1 11 24" in rows
    assert "order 3 2 4 4 8" in rows
    assert "hidden 3 3 13 12 1" in rows
    assert "middle 5 -1" in rows


def test_depth_does_not_mean_repetition():
    a = (0,0,0,1,12)
    assert r.ranks(a) == (1,1,1)
    assert [r.ranks(a,2,k) for k in range(5)] == [
        (0,0,0),(1,0,1),(2,0,2),(3,1,3),(4,2,4)]
    assert r.ranks(a,3,2) == (2,1,2)
    assert r.ranks((0,0,0,1,18),3,2) == (2,0,2)
    with pytest.raises(ValueError):
        r.val(0, 2)


def test_bar_matching():
    for a,b in product(range(5),repeat=2):
        for x in range(-4,a+b+1):
            for u,v in ((1,5),(4,4),(7,2)):
                assert r.cost((a,x,b),u,v)==u*a+v*b+2*min(u,v)*max(0,-x)


def test_sharp_relative_price():
    for k in range(1,10):
        x,y,z = r.invert([0]*(k-1)+[1])
        assert z==2*k
        assert y[k-1]==2 and x[k]==1
        assert all(min(a,b)==0 for a,b in zip(x,y))
    # No cost-free cancellation of common atoms.
    x,y,z = r.invert([0,-2,1])
    assert sum((a+b)*(i+1) for i,(a,b) in enumerate(zip(x,y)))==2*z


def test_one_exceptional_pair():
    for p in (2,3):
        for k in range(1,6):
            for i,j in [(1,2),(1,5),(3,4),(3,5)]:
                # Individual map ranks in a basis for the homology at each time.
                for left in range(1,6):
                    for right in range(left,6):
                        def rank(exponent):
                            if left<i or right>j:
                                return 0
                            if left==i and right==j:
                                return max(k-r.val(p**exponent,p),0)
                            return k*(1+int(i<left and right<j))
                        assert rank(0)-rank(3)==(min(k,3) if (left,right)==(i,j) else 0)


def test_graph_and_binary_bounds():
    for x,want in [(False,2),(True,1)]:
        assert abs(r.determinant(r.four(x)))==want
    for n in [2,9,31,75,127,128]:
        A=r.circuit(n)
        assert abs(r.determinant(A))==n
        assert len(A)<=2+10*(n.bit_length()-1)


def test_nested_choices():
    for m,L in product((2,3),range(1,7)):
        ticks,valid,separate = r.schedule(L,m)
        assert valid==ticks
        assert (separate-ticks)*m == ticks*(L-1)*(m-1)
    assert r.projected(2,2,3)==2
    assert r.projected(2,2,7)==0
