"""Independent coefficient check from the child list with polynomial division in z."""
import importlib.util
from math import prod
from pathlib import Path
import pytest

file=Path(__file__).resolve().parents[1]/"src/python/trees.py"
spec=importlib.util.spec_from_file_location("trees",file)
trees=importlib.util.module_from_spec(spec)
spec.loader.exec_module(trees)


def coefficients(poly,d):
    # The numerator here is z*(Phi-tI). Divide in Z[z] from the leading term.
    assert d>=1
    rest=poly.copy()
    quot=[0]*(len(rest)-d+1)
    for i in reversed(range(len(quot))):
        x=rest[i+d-1]
        quot[i]=x
        for j in range(i,i+d):
            rest[j]-=x
    assert not any(rest)
    # Restore the missing 1/z and expand powers (1+t)^(1-i).
    result=[0]*4
    for i,c in enumerate(quot):
        a=1
        for k in range(4):
            result[k]+=a*c
            a=a*(1-i-k)//(k+1)
    return result


def verify(graph,m,M,axes):
    for edges in (graph, None):
        if edges is None:
            edges=[[] for _ in graph]
            for i,pair in enumerate(graph):
                for j in pair:
                    edges[j].append(i)
        seen=set()
        todo=[0]
        while todo:
            i=todo.pop()
            if i in seen:
                continue
            seen.add(i)
            todo.extend(edges[i])
        assert seen==set(range(len(graph)))
    n=prod(p**l for p,l,*_ in axes)
    d=m//n
    ht=len(graph)+1
    weights=[[[0]*ht for _ in range(2)] for _ in range(2)]
    counts=[[0]*4 for _ in range(2)]
    inside=set()
    for j in range(2):
        root=graph[2*j][1]
        assert graph[2*j]==(2*j,root) and graph[2*j+1]==(2*j+1,root)
        todo=[(root,0)]
        while todo:
            i,t=todo.pop()
            if i<4:
                counts[j][i]+=1
                weights[i//2][j][t+1]+=1
            else:
                assert i not in inside
                inside.add(i)
                todo.extend((w,t+1) for w in graph[i])
        weights[j][j][0]-=1
        weights[j][j][1]+=1
    assert inside==set(range(4,len(graph)))
    if m==1:
        assert counts==[[1,0,1,0],[0,1,0,M+1]]
        return
    a,c=counts[0][1::2]
    b,e=counts[1][1::2]
    assert a*e-b*c==1 and min(a,b,c,e)>0
    for row in counts:
        assert row[0]==(m-1)*row[1] and row[2]==(M-1)*row[3]
    matrix={}
    for i in range(2):
        for j,(u,v) in enumerate(((e,-c),(-b,a))):
            poly=[u*x+v*y for x,y in zip(*weights[i],strict=True)]
            matrix[i,j]=coefficients(poly,d)
            assert matrix[i,j][0]==((m,M)[i]//d if i==j else 0)
    for p in {row[0] for row in axes}:
        loc=sorted([row[1:] for row in axes if row[0]==p],reverse=True)
        power=sum(l for l,*_ in loc)
        mod=p**power
        for k in range(1,4):
            length,r,y,z=loc[k-1] if k<=len(loc) else (0,0,0,0)
            power-=length
            for (i,j),v in zip(sorted(matrix),[0,-y,-z,r],strict=True):
                assert (matrix[i,j][k]-v*p**power)%mod==0


@pytest.mark.parametrize("m,M,axes",[
 (1,1,[]),(1,7,[]),(2,2,[]),(6,12,[]),
 (2,2,[(2,1,1,1,1)]),(5,25,[(5,1,0,1,1)]),
 (4,4,[(2,1,1,0,0),(2,1,0,1,0)]),
 (8,16,[(2,1,1,0,0),(2,1,0,1,0),(2,1,0,0,1)]),
 (6,6,[(2,1,-3,-1,1),(3,1,-3,-1,1)]),
 (12,24,[(2,1,0,1,1),(3,1,2,0,1)]),
 (8,8,[(2,2,1,0,1)]),
 (12,60,[(2,2,0,1,1),(3,1,0,1,1)])])
def test_from_children(m,M,axes):
    table,changes=trees.make(m,M,axes)
    verify(table,m,M,axes)
    if (m,M)==(5,25):
        assert len(table)==2082
        assert changes[0][0]==[3,2,2]
        damaged=table.copy()
        damaged[4]=(0,0)
        with pytest.raises(AssertionError):
            verify(damaged,m,M,axes)


def test_invalid_prescription():
    for m,M,axes in [(0,1,[]),(3,5,[]),(4,4,[(4,1,0,1,1)]),
        (4,4,[(2,1,0,1,0),(2,1,0,3,0)]),(2,2,[(2,2,1,0,1)]),
        (2,2,[(2,0,1,1,1)]),(1,300000,[])]:
        with pytest.raises(ValueError):
            trees.make(m,M,axes)
