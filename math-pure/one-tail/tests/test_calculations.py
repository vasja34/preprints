"""The opening bet, the incorrect correction and the boundaries of the model."""
from pathlib import Path
from runpy import run_path
import pytest

model=run_path(str(Path(__file__).resolve().parents[1]/"src/python/reference.py"))
angular,greedy=model["angular"],model["greedy"]


def test_rotation():
    for d in range(45):
        cells=angular(d)
        assert cells[-5:]==[180+2*d,540-2*d,450-d,1080,990-d]
        for axis in (1,2,4):
            assert sum(x for i,x in enumerate(cells[1:9]) if i&axis)==360


def test_assignments():
    assert len(set(model["controls"]()))==406
    x=greedy((2,1,1,0),(0,2,1,1))
    assert x[8:] == ["LRLL",3,2,1,2,1,0]
    assert x[9]+x[10]-1==4 and x[9]!=x[10]-1


def test_limits():
    for d in (-1,45,False,0.5,"5"):
        with pytest.raises(ValueError): angular(d)
    for v in ([],[3,1,0,0],[2,1,0,0],[True,1,1,1],[-1,2,1,2],None):
        with pytest.raises(ValueError): greedy([1]*4,v)
