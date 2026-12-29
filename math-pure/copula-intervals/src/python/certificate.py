"""Check the 24-rectangle proof against the words and the inferred extrema."""
import csv
from collections import Counter
import re
from pathlib import Path

from shared import DATA
from narrow import volume


def verify_words(tables):
    # Compare the actual Lean inputs to the six plans generated from the layout.
    file=Path(__file__).parents[1]/"lean/CopulaIntervals/Plans.lean"
    source=file.read_text().split("def plans :",1)[1].split("def mass",1)[0]
    words=[list(map(int,line.split(","))) for line in re.findall(r"\[([0-9,]+)\]",source)]
    assert len(words)==12 and all(sorted(w)==list(range(1,55)) for w in words)
    for plan,f in enumerate(tables):
        p,q=words[2*plan:2*plan+2]
        for i,line in enumerate(f):
            assert line==[sum(v<=j for v in p[:i]+q[:i]) for j in range(55)]


def corners(a,b,c,d):
    return [(a,c),(b,d),(a,d),(b,c)]


def certificate(tables,lo,hi):
    verify_words(tables)
    with (DATA/"rectangles.tsv").open() as data:
        rows=list(csv.reader(data,delimiter="\t"))[1:]
    assert len(rows)==24
    signs=[Counter(),Counter()]
    occurrences=Counter()
    for row in rows:
        a,b,c,d,i,j,k,l,u,v=map(int,row)
        assert 0<=i<=a<b<=j<=54 and 0<=k<=c<d<=l<=54
        assert all(lo[x][y]==hi[x][y] for x,y in corners(i,j,k,l))
        assert volume(lo,i,j,k,l)==0
        inside=corners(a,b,c,d)
        occurrences.update(inside)
        for out,sign in zip(signs,(u,v),strict=True):
            assert abs(sign)==1
            for xy,s in zip(inside,(1,1,-1,-1),strict=True):
                out[xy]+=s*sign
    assert Counter(occurrences.values())=={1:40,2:28}
    assert all(lo[x][y]==hi[x][y] for (x,y),n in occurrences.items() if n==1)
    assert sum(lo[x][y] for (x,y),n in occurrences.items() if n==1)==453
    triples=[((8,41),(13,32),(49,10)),((8,48),(22,32),(38,21))]
    for out,(a,b,c) in zip(signs,triples,strict=True):
        assert sum(v*lo[i][j] for (i,j),v in out.items() if lo[i][j]==hi[i][j])==-1
        assert {(i,j):v for (i,j),v in out.items() if v and lo[i][j]!=hi[i][j]}=={a:2,b:2,c:-2}
    values=[tuple(t[i][j] for i,j in triples[1]) for t in tables]
    assert [values[i] for i in (0,1,4)]==[(10,19,28),(10,18,27),(9,20,28)]
    assert all(x+y-z==1 for x,y,z in values)
    print("Twelve permutations, 24 empty rectangles, two identities and three pair witnesses")
