from fractions import Fraction
import importlib.util
from pathlib import Path
import pytest

ROOT=Path(__file__).resolve().parents[1]
SPEC=importlib.util.spec_from_file_location("reference", ROOT/"src/python/reference.py")
ref=importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ref)


def test_exact_counts_and_signs():
    assert len(ref.verify())==11
    assert ref.sign(0,0)==0
    assert ref.sign(3,-2)==1
    assert ref.sign(7,-5)==-1
    assert ref.sign(-4756,3363)==1
    assert ref.exact(8119,5741)==(8119,5741,13858,17221,-4756,3363)
    assert list(ref.trace(5))==[(0,0,"U"),(0,0,"L"),(-1,1,"U"),(-1,1,"L"),
        (-2,2,"U"),(-2,2,"L"),(-4,3,"U"),(-3,3,"U"),(-4,3,"L"),(-5,4,"U")]


def test_boundaries():
    for n,e,expected in [(1,0,(1,1)),(12,0,(3,2)),(13,Fraction(1,25),(7,5)),
                         (34,Fraction(1,144),(17,12)),(17221,0,(8119,5741))]:
        assert ref.choose(n,e)==expected
    for args in [(0,0),(5,-1),(4,1),(1.5,0)]:
        with pytest.raises(ValueError):
            ref.choose(*args)
    with pytest.raises(ValueError):
        ref.exact(8,5)
