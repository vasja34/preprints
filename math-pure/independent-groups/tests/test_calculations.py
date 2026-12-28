"""Uniform projections, posteriors, changed messages and the price endpoints."""
from pathlib import Path
from math import log, isclose, sqrt
from itertools import product
import importlib.util
import pytest

spec=importlib.util.spec_from_file_location("reference",Path(__file__).resolve().parents[1]/"src/python/reference.py")
r=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_exact_records():
    assert len(set(r.controls()))==626
    assert (0,0,0,1) not in r.words(4)
    for j in range(4):
        assert len({row[:j]+row[j+1:] for row in r.words(4)}) == 8


@pytest.mark.parametrize("kind",[4,7])
def test_entropy_and_padding(kind):
    for mask in range(1,256):
        s,cols,en,value = r.event(kind,mask)
        assert value <= kind*log(8/s)/3+2e-14
        if s==1:
            assert isclose(value, kind*log(2))
        if s==8:
            assert value==en==0
        q=s/8
        for p in (1/9,1/2,1):
            assert isclose(log(p/(p*q)),log(8/s))


def test_partial_message():
    for bits in (1,2,3):
        messages=2**bits
        masks=[sum(1<<i for i in range(8) if i%messages==j) for j in range(messages)]
        total=sum(r.event(7,m)[-1]/messages for m in masks)
        assert isclose(total,(messages-1)*log(2))


def test_independence_control():
    for n,rho in product((2,4,10**6),(0,1)):
        target=1/n if rho else 1
        assert all(abs(b-target)<1e-10 for b in r.prices(n,rho))


def test_changed_angle():
    vals=[r.prices(6000,angle) for angle in (0,.25,1/sqrt(3),.95,1)]
    assert all(max(v)-min(v)<1e-10 for v in vals)
    assert all(a[0]>b[0] for a,b in zip(vals,vals[1:]))
    assert abs(vals[-1][-1]-1/6000)<1e-16


def test_bad_input():
    for pair in ((4,0),(7,256),(5,4)):
        with pytest.raises(ValueError):
            r.event(*pair)
    for pair in ((1,.2),(4,1.01)):
        with pytest.raises(ValueError):
            r.prices(*pair)
    with pytest.raises(ValueError):
        r.simpson(lambda x:x,0,1,3)
