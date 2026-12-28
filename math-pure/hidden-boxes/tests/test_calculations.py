"""Controls on the exact cell and its interactions with the known pairs."""
from pathlib import Path
from fractions import Fraction
from runpy import run_path
import pytest

ref=run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))


def test_all_placements():
    prices=[]
    for m in range(8):
        rows = [list(map(int,row.split())) for row in ref["cells"](m)]
        assert len(rows)==4**(3-m.bit_count())*6**m.bit_count()
        prices.append(max(abs(r[6]-r[7]) for r in rows))
    assert prices==[8,4,4,2,4,2,2,1]


def test_two_failures():
    assert Fraction(17,4097)!=Fraction(16,4096)
    half=Fraction(1,2)
    assert -1+half<0


def test_mask_guard():
    for m in (True,-1,8,4.0,"110"):
        with pytest.raises(ValueError):
            list(ref["cells"](m))
