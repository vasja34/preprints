"""Shared finite checks. Native results are compared as complete records."""
from itertools import permutations, product
from pathlib import Path
import json
import subprocess
import sys
import small

DATA = Path(__file__).resolve().parents[1]/"data"
PINS = {"11":0, "14":1, "22":1, "23":1, "32":1, "34":2, "36":3,
        "41":1, "43":2, "45":3, "54":3, "55":4, "63":3, "66":5}
DELETIONS = ("1536274","5136274","3516274","3156274","2516374","2561374","2471536",
             "2536174","4157236","2451736","2461375","2461735","2461573","2461537")
A, B = "4137526","2561374"


def prefix(word):
    seq = tuple(map(int,word))
    n = len(seq)
    if sorted(seq) != list(range(1,n+1)):
        raise ValueError("One occurrence of each column is required.")
    return [[sum(c<=j for c in seq[:i]) for j in range(n+1)] for i in range(n+1)]


def mix(x=A, y=B):
    p,q = prefix(x),prefix(y)
    if len(p) != len(q):
        raise ValueError("Word sizes differ.")
    return [[a+b for a,b in zip(u,v)] for u,v in zip(p,q)]


def native(exe):
    return subprocess.check_output([str(exe.resolve())],text=True)


def verify_small(compare=None):
    lines=(DATA/"intervals.tsv").read_text().splitlines()
    assert len(lines)==8
    for n in range(1,7):
        row=(n,*small.check(n))
        assert row==tuple(map(int,lines[n].split()))
        print("Small intervals",*row,flush=True)
    if compare:
        assert native(compare/"intervals").splitlines()==lines
    h=mix()
    def misses(t):
        return {key for key,r in PINS.items() if t[int(key[0])][int(key[1])]!=r}
    for key,word in zip(PINS,DELETIONS,strict=True):
        assert misses(prefix(word))=={key}
    for key,r in PINS.items():
        assert h[int(key[0])][int(key[1])]==2*r
    assert all(x!=y for x,y in zip(A,B))
    assert h[3][3]==3
    assert not any(not misses(prefix(p)) for p in permutations("1234567"))
    # Verify both linear forms on a basis of all 49 prefix coordinates.
    for u,v in product(range(1,8),repeat=2):
        T=lambda i,j:int((i,j)==(u,v))
        def delta(i,j):
            return T(i,j)+T(i-1,j-1)-T(i,j-1)-T(i-1,j)
        upper=sum(delta(i,j) for i,j in product(range(2,5),repeat=2)
                  if (i,j) not in {(3,3),(4,4)})
        lower=sum(delta(i,j) for i,j in product(range(4,7),repeat=2)
                  if (i,j)!=(5,5))+delta(4,4)
        assert upper==T(1,1)-T(1,4)-T(4,1)-T(2,2)+T(2,3)+T(3,2)+T(3,4)+T(4,3)-2*T(3,3)
        assert lower==T(6,6)-T(3,6)-T(6,3)-T(5,5)+T(4,5)+T(5,4)-T(3,4)-T(4,3)+2*T(3,3)
    print("Order seven: 49 coefficient tests and 14 deletion witnesses")
    return h
