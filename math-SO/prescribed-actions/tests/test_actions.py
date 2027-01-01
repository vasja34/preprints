"""Small tests for the arithmetic behind the two large controls."""
from itertools import permutations, product
from pathlib import Path
import sys
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"src/python"))
import actions as A


def test_small_actions():
    balanced, comb = A.mini(False), A.mini(True)
    assert len(balanced) == len(comb) == 4
    assert (0,1,1,0) in comb - balanced
    assert (0,1,1,1) in balanced - comb


def test_all_colour_orders():
    for seq in sorted(set(permutations("AABB"))):
        seen, leaves = set(), []
        for c in seq:
            leaves.append(2*(c=="B") + int(c in seen))
            seen.add(c)
        a,b,c,d = leaves
        for comb in [True, False]:
            graph = A.small(comb)
            graph[4:7] = [(c,d), (b,4), (a,5)] if comb else [(c,d), (a,b), (5,4)]
            raw = A.shift(A.relation(graph,(2,2)))
            depth = (1,2,3,3) if comb else (2,2,2,2)
            x,y = [sum(d for d,k in zip(depth,seq) if k==i) for i in 'AB']
            image = A.span(A.specialize(raw,(1,)),(2,2))
            assert image == A.span(A.upper(raw,5,4),(2,2))
            assert image == A.span([A.ID,(0,(x+1)%2,1,(y+1)%2)], (2,2))
            assert ((0,1,1,0) in image) == (x%2==0 and y%2==1)


def test_invalid_cut_and_period():
    graph = A.small(True)
    with pytest.raises(AssertionError):
        A.relation(graph,(3,2))
    graph[4]=(6,3)
    with pytest.raises(ValueError, match="cycle"):
        A.relation(graph,(2,2))


def test_copy_and_factor_rejection():
    g=A.tables()
    old = [row[:2] for row in g[973,"original"]]
    copied = list(g[973,"distinct"])
    A.check_copy(old,copied)
    copied[-1]=(*copied[-1][:2], -1)
    with pytest.raises(AssertionError):
        A.check_copy(old,copied)
    with pytest.raises(AssertionError):
        A.divide(A.relation(old,(16,64)), 5)


def test_project_over_nonfield():
    rows = [(2,0,3,1,2),(0,2,2,0,0),(2,0,1,1,0)]
    brute = {v[:4] for v in product(range(4),repeat=5)
             if all(sum(a*b for a,b in zip(row,v))%4==0 for row in rows)}
    assert A.span(A.project_kernel(rows,2), (4,4)) == brute


def test_labelled_target():
    expected = A.expected()
    assert len(expected)==4096
    assert (1,4,0,1) in expected
    assert (1,0,4,1) not in expected

