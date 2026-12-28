"""Numerical controls with distinct word, entropy and orientation claims."""
from itertools import product
from pathlib import Path
from runpy import run_path
import pytest

r=run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


def test_digit_example():
    assert r["unpack"](28,2,2)==((1,3),0,0)
    assert r["swap"](28,2,2)==5
    assert r["swap"](5,2,2)==28
    assert r["reports"](5,2,2)==((0,1),(0,0,1))


def test_all_fibres():
    for b,m in r["CASES"]:
        q=b**m
        assert r["counts"](b,m)==q**b//b


def test_mask_counts():
    left,right=r["masks"]()
    for v,n in [(left,90),(right,258)]:
        assert len(v)==len(set(v))==n
        assert {65535-t for t in v}==set(v)
    assert len(set(right)-set(left))>0


def test_integer_bound():
    assert 59**472*4**27 < 64**472
    assert 59**472*4**28 > 64**472


def test_tails():
    for v in product(range(-2,3),repeat=4):
        t,s=r["grid"](v)
        assert max(map(abs,v))<=2*t and t<=s
        if min(v)>=0 or max(v)<=0:assert t==s


def test_range():
    for v in [-1,64]:
        with pytest.raises(ValueError):r["swap"](v,2,2)
    with pytest.raises(ValueError):r["counts"](3,3)
    with pytest.raises(ValueError):r["unpack"](0,4,2)
    with pytest.raises(ValueError):r["decode"](0,0,1)
