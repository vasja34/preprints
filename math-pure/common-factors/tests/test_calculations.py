"""Validate the input model, the worked certificates and an unequal subdivision."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import pytest

certificate=run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))["certificate"]


def test_controls():
    rows=[certificate(m) for m in range(1,1<<15)]
    assert Counter(x[1] for x in rows)=={j:2**(15-j) for j in range(1,16)}
    for n,expected in enumerate([Fraction(10,192),Fraction(13,192),Fraction(55,768),Fraction(223,3072)]):
        step=8//(2**n)
        mask=sum(1<<(k-1) for k in range(8,16,step))
        assert Fraction(certificate(mask)[5],12*4096)==expected


def test_changed_width():
    assert certificate(128+8192)[4:]==(224,3136,30,43)
    assert certificate(128+2048)[4:]==(128,3328,30,43)
    assert 2560 < 12*4096//16 < 3328


def test_bad_grid():
    for mask in [False,0,1<<15,-1,0.25,"21",None]:
        with pytest.raises(ValueError):
            certificate(mask)
