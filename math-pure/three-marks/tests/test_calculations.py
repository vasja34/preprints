"""Check the concrete windows, including a deliberately ineffective transformation."""
from pathlib import Path
from itertools import product
import importlib.util
import pytest

spec=importlib.util.spec_from_file_location("reference",Path(__file__).resolve().parents[1]/"src/python/reference.py")
r=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_control_size():
    assert len(r.controls()) == 393


def test_all_visible():
    for q in (4,9):
        assert r.module(36,q)==r.module(0,q)
    assert r.module(36,8)!=r.module(0,8)
    assert r.module(72,8)==r.module(0,8)
    with pytest.raises(ValueError):
        r.module(2,0)


def test_motion_preserves_selected_images():
    for n in (2,3,4,6):
        a = r.basis(2,16,0,2)
        for t in product(range(n),repeat=3):
            v=tuple(sum(c*y for c,y in zip(t,col)) for col in zip(*a))
            assert all((x-y)%n==0 for x,y in zip(v,r.rotate(v,n)))


def test_identity_fails():
    a=(2,16,0)
    for i in range(3):
        assert r.paired(a,a,0,i) == 3
        assert r.paired(a,a,1,i) == 6


def test_distinct_subspaces_and_equal_windows():
    for l in range(2,13):
        n=l*l-1
        assert r.module(l,n)=={(l*t%n,t) for t in range(n)}
        assert r.eliminate([(1,l),(l,1)])==2
