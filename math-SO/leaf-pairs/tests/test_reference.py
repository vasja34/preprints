from itertools import combinations
from pathlib import Path
import runpy

import pytest

ref=runpy.run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


@pytest.mark.parametrize("bad", [[], [-1], [True], [1.5], [4,1], [2,2,2], [0,0]])
def test_validate(bad):
    with pytest.raises(ValueError):
        ref["validate"](bad)


def test_counterexample_and_limits():
    d=(2,2,2,3,3)
    q={(0,1),(3,4)}
    assert ref["validate"]([0])==(1,)
    for bad in [{(0,0)},{(0,5)},{(1,0)}]:
        with pytest.raises(ValueError):
            list(ref["pools"](d,bad))
    assert list(ref["pools"](d,q))[0]==(0,1,[2,3,4],4,4)
    a,b=[ref["record"](t,d) for t in ref["witness"](d,q)]
    assert all(a[e]==b[e] for e in q)
    assert {e:abs(a[e]-b[e]) for e in a if a[e]!=b[e]}=={
        (i,j):1 for i in (0,1) for j in (2,3,4)}
    assert ref["witness"](d,{(0,1),(0,2)}) is None
    assert ref["witness"]((1,2,3,3),set()) is None
    assert ref["pack"]([0,1,2,3],(2,1,1,1),2)==[[0],[1,2]]
    with pytest.raises(ValueError):
        ref["pack"]([0,1],(2,1),2)
    with pytest.raises(ValueError):
        ref["build"]([(2,0),(1,1)])


def test_surplus_and_order():
    # Leave four names outside the exchange and keep all their observations.
    d=(3,)*8
    q={(i,j) for i,j in combinations(range(8),2) if j>=4}
    a,b=[ref["record"](t,d) for t in ref["witness"](d,q)]
    assert all(a[e]==b[e] for e in q)
    assert sum(a[e]!=b[e] for e in a)==4
    d=(3,2,2,3,2)
    assert ref["witness"](d,{(1,2),(1,4)}) is None
