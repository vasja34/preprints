"""Exact certificates for sensitivity to one corner on three to five levels."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parents[1]

from itertools import combinations_with_replacement

def trees(n):
    # Directly join subtree multisets. U stores the edges below a node.
    cells = [(i,j) for i in range(1,n+1) for j in range(i,n+1)]
    z = (0,)*len(cells)
    def add(*args): return tuple(map(sum,zip(*args)))
    def e(i,j): return tuple(int(c==(i,j)) for c in cells)
    U = {}
    T = set()
    for j in range(1,n+1):
        children = [z] + [add(e(i,j),u) for i in U for u in U[i]]
        U[j] = {add(a,b) for a,b in combinations_with_replacement(children,2)}
        T.update(add(e(j,j),child) for child in children)
    assert max(map(sum,T)) == 2**(n-1)
    assert all(sum(x for (i,j),x in zip(cells,t) if i==j) == 1 for t in T)
    return cells,sorted(T)


def rule(n,i,j,k):
    S=2**(n-1);W=S-k+1;q=2**j;u=2**i;x=q//2-2*u;y=q//2-u
    if k<=1 or k>S:return 'constant'
    if k==2:return 'witness' if i==0 else 'two'
    if x>=W:return 'large-loss'
    if W==3*y and (S>=4*q or x==0 and S>=2*q):return 'exception'
    return 'witness'

def direction(cells,i,j,sign):
    step={(i+1,j):sign,(i+1,j+1):-sign,(i,j):-sign,(i,j+1):sign}
    return tuple(step.get(c,0) for c in cells)
def sums(*args):return tuple(map(sum,zip(*args)))
def slack(cells,m,j):
    return sum(t*(2*(a==j)-(b==j)) for (a,b),t in zip(cells,m))
def corner(cells,m,i,j):
    return sum(t for (a,b),t in zip(cells,m) if i<a<=b<=j)
def pairs(cells,T,i,j,sign,k,cost):
    col=j+int(sign>0)
    a=cells.index((i+1,col))
    other=2*j+1-col
    left=[w for w,t in enumerate(T) if t[a]]
    right=[w for w,t in enumerate(T) if (t[cells.index((i,other))] if i else slack(cells,t,other))]
    def key(p):return -sum(100*(sum(T[w])==k-1)+min(k-1,sum(T[w]))-100*(cost[w]>0) for w in p)
    return sorted(product(left,right),key=key)

def exact(cells,T,cost,m,x,dual=None):
    weights=[(a,Q(b)) for a,b in x]
    assert all(0<=a<len(T) and b>0 for a,b in weights)
    assert all(sum(T[a][l]*b for a,b in weights)==target for l,target in enumerate(m))
    f=sum(cost[a]*b for a,b in weights)
    assert sum(sum(T[a])*b for a,b in weights)==sum(m)
    if dual is not None:
        y=list(map(Q,dual));assert len(y)==len(cells)
        def dot(v):return sum(a*b for a,b in zip(v,y) if a)
        assert all(dot(t)<=c for t,c in zip(T,cost)) and dot(m)==f
    return f

def verify(cells,T,n,i,j,k,cost,doc):
    if 'complete' in doc:
        x=iter(doc['complete']);count=0
        for sign in [1,-1]:
            d=direction(cells,i,j,sign)
            for a,b in pairs(cells,T,i,j,sign,k,cost):
                end=sums(T[a],T[b],d)
                assert min(end)>=0 and min(slack(cells,end,h) for h in range(1,n+1))>=0
                budget=cost[a]+cost[b]
                if budget==sum(end) or sum(end)<k:continue
                assert exact(cells,T,cost,end,next(x))<=budget
                count+=1
        assert list(x)==[]
        return ('exception',count,'','')
    sign,a,b=doc['pair']
    assert sign in [1,-1]
    start=sums(T[a],T[b])
    end=sums(start,direction(cells,i,j,sign))
    for t in range(1,n+1):
        for u in range(t):
            assert corner(cells,end,u,t)-corner(cells,start,u,t)==sign*int((u,t)==(i,j))
    f=exact(cells,T,cost,start,*doc['left'])
    g=exact(cells,T,cost,end,*doc['right'])
    assert 0<=f<g<=sum(start)
    return ('witness',1,str(f/sum(start)),str(g/sum(end)))

def main():
    file=ROOT/'data'/'pair-certificates.json'
    cert= json.loads(file.read_text())
    visited=set()
    print('n\ti\tj\tK\tL\toutcome\tchecked\tP_before\tP_after')
    for n in [3,4,5]:
        cells,T=trees(n)
        for j in range(2,n):
            for i in range(j-1):
                for k in range(1,2**(n-1)+2):
                    expected=rule(n,i,j,k)
                    row=(expected,0,'','')
                    if expected in ['witness','exception']:
                        key=','.join(map(str,(n,i,j,k)))
                        visited.add(key)
                        c=[sum(t)*int(sum(t)>=k) for t in T]
                        row=verify(cells,T,n,i,j,k,c,cert[key])
                        assert row[0]==expected
                    print(n,i,j,k,2*k,*row,sep='\t')
    assert visited==set(cert)
if __name__=='__main__':main()
