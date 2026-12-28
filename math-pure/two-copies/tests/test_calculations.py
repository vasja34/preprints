"""True rational ranks and the scope of their orbit interpretation."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import pytest

r=run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


def test_real_matrices():
    for d in [2,7]:
        o=r["operators"](d)
        assert len(set(o))==(2 if d==2 else 6)
        assert all(r["rank"](a)==d for a in o)
        for i,j,x,y in r["readings"](d):
            assert x==(d if d==2 or i==j else 0)
            assert y==(d if o[i]==o[j] else 0)


def test_span():
    pair=r["readings"](7)
    over_q=Fraction(sum(u[2] for u in pair),36*49)
    over_k=Fraction(sum(u[3] for u in pair),36*7)
    assert over_q==Fraction(1,42) and over_k==Fraction(1,6)
    assert over_k-over_q==Fraction(1,7)
    assert 1-over_q/4==Fraction(167,168)
    assert 1-over_k/4==Fraction(23,24)


def test_layers():
    for i in range(1,6):
        for j in range(1,6):
            assert r["block"](i,j)==min(i,j)
    assert r["distribution"]([1,0,1,0,0])==(4,6)
    assert r["distribution"]([0,1,0,0,0])==(2,2)


def test_bad_inputs():
    with pytest.raises(ValueError):r["operators"](5)
    with pytest.raises(ValueError):r["block"](2,0)
    with pytest.raises(ValueError):r["distribution"]([0,1])
    with pytest.raises(ValueError):r["distribution"]([-1]*5)
    with pytest.raises(ValueError):r["multiply"]((1,0),(1,0,0))


def test_output():
    rows=r["controls"]()
    assert len(rows)==len(set(rows))==3217
    assert "repeat 7 3 1764 36" in rows
    assert "repeat 2 3 4 4" in rows
    assert rows[-1]=="length 4 4 4 4 4 60 880"
