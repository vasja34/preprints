"""Reconstruct all 32768 small cubes directly in probability coordinates."""
from bisect import bisect_right
from collections import defaultdict
from itertools import product
from math import prod
import os
from pathlib import Path
import subprocess

UNIT = 262144


def endpoints(interior):
    return (6,8,9,10,12,16) if interior else (6,8,15,16)


def markings(interior, p):
    """Return twice the signed L/H weight and four times the correction weight."""
    if p in (6,7):
        return 1, -1 if interior else -2
    if p == (8 if interior else 15):
        return -2,4
    if interior and p in (10,11):
        return 0,-1
    return 0,0


def prefix(table, shape):
    result = dict(table)
    for axis in range(3):
        for key in product(*(range(q) for q in shape)):
            if not key[axis]:
                continue
            previous=list(key)
            previous[axis]-=1
            result[key]+=result[tuple(previous)]
    return result


def cells(mask):
    if type(mask) is not int or not 0<=mask<8:
        raise ValueError("Choose a three-bit placement.")
    sides = tuple(bool(mask & (4>>i)) for i in range(3))
    marks = [[markings(b,p) for p in range(16)] for b in sides]
    ends = tuple(map(endpoints,sides))
    shape = tuple(map(len,ends))
    raw=defaultdict(int)
    fixed=defaultdict(int)
    pairs = defaultdict(int)
    negatives = []
    for ijk in product(range(16),repeat=3):
        flags=[marks[i][x] for i,x in enumerate(ijk)]
        value=64+16*prod(a for a,_ in flags)
        repaired=value+prod(s for _,s in flags)
        if value<0:
            negatives.append((ijk,value))
        assert repaired>=0
        key=tuple(bisect_right(ends[i],x) for i,x in enumerate(ijk))
        raw[key]+=value
        fixed[key]+=repaired
        for i in range(3):
            ij=ijk[:i]+ijk[i+1:]
            pairs[i,ij,0]+=value
            pairs[i,ij,1]+=repaired
    assert len(pairs)==1536 and set(pairs.values())=={UNIT//256}
    assert negatives==[(tuple(8 if b else 15 for b in sides),-64)]
    assert sum(raw.values())==sum(fixed.values())==UNIT
    start=prefix(raw,shape)
    end=prefix(fixed,shape)
    assert max(abs(start[k]-end[k]) for k in start)==64>>sum(sides)
    if mask==7:
        corners = [start[t]//64 for t in product([1,2],repeat=3)]
        assert corners == [514,576,576,648,576,648,648,729]
    for point in sorted(raw):
        out=[mask,*(ends[j][x] for j,x in enumerate(point))]
        for table in raw,fixed,start,end:
            q,r=divmod(table[point],8)
            assert r==0
            out.append(q)
        yield ' '.join(map(str,out))


def controls():
    return [row for m in range(8) for row in cells(m)]


if __name__ == "__main__":
    rows=controls()
    assert len(rows)==1000
    print("8 placements, 32768 fine cells, every pair margin and all 1000 coarse cells checked.")
    if target:=os.environ.get("CARGO_TARGET_DIR"):
        binary=Path(target)/"release"/"hidden-boxes-controls"
        results=subprocess.check_output([binary],text=True).splitlines()
        assert len(results)==len(rows)
        for actual,expected in zip(results,rows):
            assert actual==expected,(actual,expected)
        print("Python and Rust agree on every mass and cumulative sum before and after repair.")
    else:
        print("Run the verification script to include the Rust comparison.")
