"""Independent witnesses for both prices, the sparse scan and the rank controls."""
from itertools import combinations
from fractions import Fraction as Q
import importlib.util
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location("reading",Path(__file__).resolve().parents[1]/"src/python/reference.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_named_records_and_boundaries():
    rows=r.controls()
    assert len(rows)==len(set(rows))==3043
    assert "complete 3 3 3 1/32" in rows and "grid 16 7" in rows
    assert r.greedy(1)==[] and r.greedy(Q(101,100))==[1]
    assert r.greedy(4)==[1] and r.greedy(Q(401,100))==[2,1]
    assert r.greedy(16)==[4,2,1]
    assert r.bend(Q(1,4),Q(1,2),Q(1,3))==Q(1,18)
    assert r.bend(Q(1,4),1,Q(1,2))==Q(1,6)
    with pytest.raises(ValueError):
        r.fixed(-1,[16])
    with pytest.raises(ValueError):
        r.bend(1,1,1)
    with pytest.raises(ValueError):
        r.sparse(16,5,0)
    with pytest.raises(ValueError):
        r.complete(16,[1],[[(Q(1),Q(3,2))]])


def test_sparse_prices_and_dangerous_power():
    assert r.sparse(16,5,5)==([1,2,3,4,6],Q(1,80))
    assert r.sparse(16,16,8)==([1],Q(15,256))
    pure=[(Q(1,4),Q(1))]
    mixed=[(Q(1,2),Q(1,2))]
    for j in (1,2):
        assert r.reading(pure,Q(1,j))==r.reading(mixed,Q(1,j))
    assert r.reading(pure,Q(1,3))-r.reading(mixed,Q(1,3))==Q(1,12)


def test_omission_against_all_subsets():
    values=(1,3,11,16,16,17,17,20,22,22,32,49)
    for D in (3,8,12,16,18,24,26):
        p,q,b=r.fixed(D,values)
        m=[i for i,d in enumerate(values) if D<=d<2*D]
        subsets=[a for j in range(len(m)+1) for a in combinations(m,j)]
        best=max(sum(values[i] for i in a) for a in subsets
                 if sum(2*D-values[i] for i in a)<=2*D)
        assert q-p==sum(values[i] for i in m)-best
        assert set(b)<=set(m)


def test_shared_zero_tight_and_empty():
    assert r.fixed(16,(1,16,16))==(7,7,(1,2))
    assert r.fixed(16,(1,16,16,16))==(7,23,(1,2))
    law,err=r.complete(16,[1,16,16],[[(Q(1,16),Q(1))],[],[]])
    assert err==Q(1,32)
    assert r.reading(law[0],Q(1,16))==Q(1,32)
    assert all(r.reading(law[i],1)==Q(1,4) for i in (1,2))
    empty,err=r.complete(16,(1,16,16),[[],[],[]])
    assert err==Q(1,32) and all(r.reading(empty[i],1)==Q(1,2) for i in (1,2))


def test_matrix_check():
    assert r.graph_rank(0)==0 and r.graph_rank(3**6-1)==3
    assert r.graph_rank(1+3**5)==2 and r.graph_rank(1+3+3**3)==2
