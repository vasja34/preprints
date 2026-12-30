"""Fresh exact cases, invalid inputs and the distinction between absence and omission."""
from itertools import combinations, permutations
from pathlib import Path
import runpy

import pytest

module = runpy.run_path(str(Path(__file__).resolve().parents[1]/"src/python/reconstruct.py"))
solve, signature, width = (module[k] for k in ("reconstruct","signature","width"))


def test_two_blocks():
    laws=[[0,1,2,1,3,2],[3,4,5,5,3,2]]
    p=solve(7,laws)
    assert p["minimum"]==3 and p["settings"]==[0,6,9,1,7,-8,2]
    assert solve(7,laws,-4)["settings"]==[0,-8,-12,1,-7,13,2]
    with pytest.raises(ValueError,match="too few"):
        solve(7,laws,2)


def test_six_letters_and_orientation():
    laws=[[0,1,2,1,3,2]]
    assert solve(6,laws)["settings"]==[0,6,9,1,4,2]
    assert solve(6,laws,-4)["settings"]==[0,-8,-12,1,-3,2]
    assert solve(3,laws)["minimum"]==1
    assert solve(5,[[0,1,2,5,3,2]])["settings"]==[0,4,-6,1,3]
    assert width(1,2)==4 and width(1,5)==6 and width(2,10)==10


def test_empty_and_loose():
    for n in range(10):
        assert solve(n,[])["minimum"]==max(1,(n+1)//2)
    assert solve(0,[])["settings"]==[]


def test_law_from_endpoints():
    # For one strip enumerate all three radii independently and count incidences.
    for centers in permutations([-2,0,1,2],3):
        found=[]
        for r in permutations(range(1,5),3):
            edges=[{c-t,c+t} for c,t in zip(centers,r)]
            if not edges[0]^edges[1]^edges[2]:
                found.append([0,1,2,*r])
        # Equal gaps can require repeated radii.
        from itertools import product
        for r in product(range(1,5),repeat=3):
            if len(set(r))==3:
                continue
            ends=[c+sign*t for c,t in zip(centers,r) for sign in (-1,1)]
            if all(ends.count(v)%2==0 for v in ends):
                found.append([0,1,2,*r])
        assert len(found)==1 and found==signature(1,centers)
        for d in [-3,1,2,7]:
            p=solve(3,found,d)
            assert p["minimum"]==1
            for i,j in combinations(range(3),2):
                assert abs(p["settings"][i]-p["settings"][j])==abs(d*(centers[i]-centers[j]))


def test_all_absences_checked():
    full=signature(1,[0,1,2,3])
    with pytest.raises(ValueError,match="do not agree"):
        solve(4,full[:-1])
    with pytest.raises(ValueError,match="overlapping"):
        solve(4,full[:2])
    with pytest.raises(ValueError,match="inconsistent"):
        solve(4,[full[0],[0,1,3,2,3,4]])
    with pytest.raises(ValueError,match="line"):
        solve(3,[[0,1,2,1,1,1]])


@pytest.mark.parametrize("args", [(-1,[]),(3,[],0),(3,[],True),(2,[[0,1,2,1,2,1]]),
     (3,[[0,1,2,1,2,1]]*2),(3,[[0,0,2,1,2,1]]),(3,[[0,1,2,1,True,1]]),
     (3,[[1,2]]),(3,[[0,1,2,1,2,0]])])
def test_bad_inputs(args):
    with pytest.raises(ValueError):
        solve(*args)


def test_collisions_and_domain():
    for d,centers in [(0,[1]),(1,[1,1]),(1,[0,2.5])]:
        with pytest.raises(ValueError):
            signature(d,centers)
    with pytest.raises(ValueError):
        width(2,2)
