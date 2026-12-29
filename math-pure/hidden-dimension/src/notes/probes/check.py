"""Rational rank verification for optional linear tree probes. Standard library only."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
from random import Random
import sys

def losses(w):
    return [2**v-2**i for v in range(1,w.bit_length()+1)
            for i in reversed(range(v)) if 2**v-2**i<w]

def append_independent(basis,row):
    # Integer row reduction without division, cancelling content.
    row=list(row)
    for j,v in sorted(basis.items()):
        if row[j]:
            row=[a*v[j]-b*row[j] for a,b in zip(row,v)]
            g=gcd(*row)
            if g>1: row=[a//g for a in row]
    for j,a in enumerate(row):
        if a:
            basis[j]=row
            return True
    return False

def price(w,d,order):
    # Introduce coins in this order. For each one, charge as little as
    # compatible with all covering inequalities on the current prefix.
    q=1
    p={}
    dp=[0]+[q]*w
    for x in order:
        a,b=0,1
        for k in range(1,(w+x-1)//x+1):
            diff=q-dp[max(0,w-k*x)]
            if diff*b>a*k: a,b=diff,k
        g=gcd(a,b)
        a//=g
        b//=g
        assert a>0
        if b>1:
            dp=[v*b for v in dp]
            p={e:v*b for e,v in p.items()}
            q*=b
        p[x]=a
        for t in range(1,x+1):
            if a<dp[t]: dp[t]=a
        for t in range(x+1,w+1):
            c=dp[t-x]+a
            if c<dp[t]: dp[t]=c
        assert dp[w]==q
    assert all(dp[w-e]+p[e]==q for e in d)
    return [q]+[p[e] for e in d]

def doubled(w):
    coins=losses(w)[1:]
    def partitions(j,t,mask):
        if t==0:
            assert (mask>>w)&1
            return 1
        count=0
        for i in range(j,len(coins)):
            e=coins[i]
            if e>t: break
            count+=partitions(i,t-e,mask|(mask<<e)|(mask<<(2*e)))
        return count
    return partitions(0,w-1,1)

def upper_rank(w):
    d=losses(w)
    pairs=sum(e*2<=w and w-e in d for e in d)
    return len(d)+1-pairs-int(w in [6,14,30])

def high(w):
    rng=Random(w)
    d=losses(w)
    target=upper_rank(w)
    basis={}
    for k in range(1,5001):
        v=price(w,d,rng.sample(d,len(d)))
        if w in (6,14,30): assert v[2]==2*v[1]
        if append_independent(basis,v) and len(basis)==target: return k
    raise AssertionError((w,target,len(basis)))

@lru_cache(None)
def trees(n):
    I=tuple((i,j) for j in range(1,n+1) for i in range(1,j+1))
    def cell(i,j):
        return tuple(int(c==(i,j)) for c in I)
    def add(x,y):
        return tuple(a+b for a,b in zip(x,y))
    @lru_cache(None)
    def descendants(j,root):
        one={cell(0,0)}
        for i in range(1,j):
            for a in descendants(i,False): one.add(add(cell(i,j),a))
        if root: return {add(cell(j,j),a) for a in one}
        return {add(a,b) for a,b in combinations_with_replacement(one,2)}
    t=tuple(sorted(a for j in range(1,n+1) for a in descendants(j,True)))
    return I,t

def proj(n,y):
    I,_=trees(n)
    return [y[I.index((i,j))]-y[I.index((i,n))]
            for j in range(2,n) for i in range(1,j)]

def verify(n,k,q,y):
    I,T=trees(n)
    assert len(y)==len(I) and q>0
    basis={}
    for a in T:
        s=sum(a)
        gap=q*s*(s>=k)-sum(t*p for t,p in zip(a,y))
        if gap<0: return False
        if gap==0 and len(basis)<len(y): append_independent(basis,a)
    return len(basis)==len(y)

def low():
    ranks={}
    path=Path(__file__).with_name('vertices.txt')
    for row in path.read_text().splitlines():
        n,k,q,*y=map(int,row.split())
        assert verify(n,k,q,y)
        basis=ranks.setdefault((n,k),{})
        assert append_independent(basis,proj(n,y))
    for n in range(4,7):
        for k in range(2**(n-3)+1,2**(n-2)+1):
            assert len(ranks[n,k])==(n-1)*(n-2)//2
        print('n',n,'tree count',len(trees(n)[1]),'cutoffs', [k for i,k in ranks if i==n])

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python with assertions enabled.')
    upper=int(sys.argv[1]) if len(sys.argv)>1 else 512
    assert [doubled(w) for w in (6,14,30)]==[1,12,230]
    ntrials=[]
    for w in range(1,upper+1):
        ntrials.append(high(w))
        if w%32==0 or w==upper:
            print('W through',w,'max trials',max(ntrials),flush=True)
    print('ranks at W=1..32', [upper_rank(w) for w in range(1,33)])
    low()
