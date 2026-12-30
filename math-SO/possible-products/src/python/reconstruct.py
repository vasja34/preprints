"""Reconstruct a panel from compulsory triples. Input labels are positive run lengths."""
import argparse
import json
import math
from itertools import combinations


def width(v, w):
    """Entry width for the complete local rows with centers 0 < v < w."""
    if not (is_int(v) and is_int(w) and 0 < v < w):
        raise ValueError("need integers 0 < v < w")
    g = math.gcd(v, w)
    r = w // g
    return 4 if r == 2 else (6 if g == 1 else 2*r)


def is_int(x):
    return type(x) is int


def signature(d, settings):
    if not is_int(d) or not d or not all(map(is_int, settings)):
        raise ValueError("need a nonzero integer and integer settings")
    if len(set(settings)) != len(settings):
        raise ValueError("duplicate setting")
    out = []
    for i,j,k in combinations(range(len(settings)), 3):
        a,b,c = settings[i],settings[j],settings[k]
        if (a-b)%d or (a-c)%d:
            continue
        out.append([i,j,k,abs((b-c)//d),abs((a-c)//d),abs((a-b)//d)])
    return out


def reconstruct(n, laws, d=None):
    """Missing triples mean certified absence. Return a signed coefficient and its settings."""
    if not is_int(n) or n<0 or not isinstance(laws,list):
        raise ValueError("need a tag count and list of laws")
    if d is not None and (not is_int(d) or d==0):
        raise ValueError("the signed coefficient must be a nonzero integer")
    edges=[{} for _ in range(n)]
    seen=set()
    for row in laws:
        if not isinstance(row,list) or len(row)!=6 or not all(map(is_int,row)):
            raise ValueError("use [i,j,k,x,y,z] with integer tags and positive inputs")
        i,j,k,x,y,z=row
        if not (0<=i<j<k<n and min(x,y,z)>0) or (i,j,k) in seen:
            raise ValueError("invalid or repeated triple")
        seen.add((i,j,k))
        for u,v,t in [(j,k,x),(i,k,y),(i,j,z)]:
            if edges[u].setdefault(v,t)!=t:
                raise ValueError("inconsistent distance")
            edges[v][u]=t
    used=set()
    blocks=[]
    loose=[]
    for a in range(n):
        if a in used:
            continue
        if not edges[a]:
            loose.append(a)
            continue
        block={a,*edges[a]}
        if any(set(edges[i])!=block-{i} for i in block):
            raise ValueError("overlapping or incomplete blocks")
        b=min(block-{a})
        p={a:0,b:edges[a][b]}
        for k in sorted(block-{a,b}):
            m=edges[a][k]
            choices=[t for t in [m,-m] if abs(t-p[b])==edges[b][k]]
            if len(choices)!=1:
                raise ValueError("distances do not fit a line")
            p[k]=choices[0]
        used.update(block)
        blocks.append(p)
    minimum=max(1,len(blocks)+(len(loose)+1)//2)
    def place(coeff):
        settings=[None]*n
        for t,block in enumerate(blocks):
            for i,v in block.items():
                settings[i]=t+coeff*v
        for j,i in enumerate(loose):
            settings[i]=len(blocks)+j//2+coeff*(j%2)
        return settings
    settings=place(minimum)
    if signature(minimum,settings)!=sorted(laws):
        raise ValueError("the reconstructed signatures do not agree")
    if d is None:
        d=minimum
    if abs(d)<minimum:
        raise ValueError(f"too few ranges, minimum {minimum}")
    settings=place(d)
    if signature(d,settings)!=sorted(laws):
        raise AssertionError("failed recoding")
    return dict(blocks=blocks,loose=loose,minimum=minimum,coefficient=d,settings=settings)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tags',type=int)
    parser.add_argument('laws',type=json.loads,help="JSON list of [i,j,k,x,y,z] rows")
    parser.add_argument('--coefficient',type=int)
    a=parser.parse_args()
    try:
        print(json.dumps(reconstruct(a.tags,a.laws,a.coefficient)))
    except ValueError as exc:
        parser.error(str(exc))

