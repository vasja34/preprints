"""Validate the two experiments and the certificate on each measured calendar."""
import importlib.util
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import pytest

spec=importlib.util.spec_from_file_location("hidden",Path(__file__).resolve().parents[1]/"src/python/reference.py")
r=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_input_sizes():
    assert r.entropies(0)==r.entropies(1)==[0,10,7,12,7,12,13,13]
    for i in (-1,8192):
        with pytest.raises(ValueError):
            r.reports(i,False)


def test_triple():
    d,e=r.certificate([0,1,3],False)
    assert d==[F(36,55),F(228,275),F(228,275)] and not e
    t,e=r.certificate([0,1,3],True)
    assert t==[F(336,527),F(432,527),F(432,527)] and e>0
    assert r.gap([0,1,3])==F(5172,144925)


def test_altered():
    assert r.gap([])==r.gap([0,1,2])==r.gap([0,2,3])==0
    assert r.origins([0,1,3,4])==[0]
    assert r.origins(range(5))==[0,1]
    assert r.gap([-3,-2,0])==r.gap(r.P)
    assert r.gap([0,1,3,10,11,13])==2*r.gap(r.P)
    assert r.gap(range(5))!=2*r.gap(r.P)


def test_chambers():
    assert r.correction([1,1,1])==F(3,2)
    assert r.correction([1,1,5])==r.correction([1,1,2])==2
    for n in (3,4,5):
        for v in product(range(4),repeat=n):
            u=r.correction(v)
            assert F(n,n-1)*min(v)**2<=u<=F(n,n-1)*max(v)**2
            assert r.correction([2*x for x in v])==4*u
    for v in ([],[1,0],[-1,2,3]):
        with pytest.raises(ValueError):
            r.correction(v)


def test_finite_thinning():
    first=[i for i in range(256) if i.bit_count()<=3 and r.origins([j for j in range(8) if i>>j&1])]
    assert first==[11<<i for i in range(5)]
    assert all((i.bit_count()==3) for i in first)
