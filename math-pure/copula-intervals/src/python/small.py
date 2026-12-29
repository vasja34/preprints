"""Exact enumeration of tight alternating-sign intervals of orders 1 through 6."""
from itertools import combinations, permutations
from functools import lru_cache
import sys

def check(n):
    # Each entry of H between L=max(i+j-n,0) and U=min(i,j)
    # is encoded by (H-L) trailing ones, and each entry has U-L bits.
    stars=[]; off=0; lower_masks=[]
    for i in range(1,n):
        for j in range(1,n):
            L,U=max(i+j-n,0),min(i,j)
            stars.append((off,L,U,i,j))
            lower_masks.append(1<<off)
            off+=U-L
    start=sum(lower_masks)
    mask=(1<<off)-1
    def encode(T):
        return sum(((1<<(T[i][j]-L))-1)<<a for a,L,U,i,j in stars)
    def decode(code):
        T=[[0]*(n+1) for k in range(n+1)]
        for i in range(n+1):T[i][n]=T[n][i]=i
        for a,L,U,i,j in stars:
            T[i][j]=L+((code>>a)&((1<<(U-L))-1)).bit_count()
        return T
    rows=[]
    for i in range(n+1):
        rows.append([tuple(sum(k<=j for k in S)for j in range(n+1))for S in combinations(range(1,n+1),i)])
    @lru_cache(None)
    def neighbours(r):
        return [t for t in rows[r[-1]+1] if all(0<=b-a<=1 for a,b in zip(r,t))]
    def asms(A):
        if len(A)==n+1:
            yield encode(A)
            return
        for t in neighbours(A[-1]): yield from asms(A+[t])
    bounds=list(asms([rows[0][0]]))
    assert len(set(bounds))==len(bounds)
    ps=[encode([[sum(k<=j for k in s[:i])for j in range(n+1)]for i in range(n+1)])for s in permutations(range(1,n+1))]
    bits=[1<<i for i in range(len(ps))]
    lows={t:sum(b for b,p in zip(bits,ps) if p&t==t)for t in bounds}
    ups={t:sum(b for b,p in zip(bits,ps) if p&t==p)for t in bounds}
    def conditions(t):
        T=decode(t)
        plus=minus=0
        offsets={(i,j):(a,L,U) for a,L,U,i,j in stars}
        for i,j in combinations(range(n+1),2):
            for k,l in combinations(range(n+1),2):
                e=T[i][k]+T[j][l]-T[i][l]-T[j][k]
                if e>=0:continue
                if e< -1:return mask+1,mask+1
                for x,y in [(i,k),(j,l)]:
                    a,L,U=offsets[x,y]
                    plus |= (1<<(a+T[x][y]-L)) if T[x][y]<U else mask+1
                for x,y in [(i,l),(j,k)]:
                    a,L,U=offsets[x,y]
                    minus |= (1<<(a+T[x][y]-L-1)) if T[x][y]>L else mask+1
        return plus,minus
    cond={t:conditions(t) for t in bounds}
    def direct_ic2(s,t):
        P,Q=decode(s),decode(t)
        for i,j in combinations(range(n+1),2):
            for k,l in combinations(range(n+1),2):
                if min(Q[i][k]+P[j][l],P[i][k]+Q[j][l]) < P[i][l]+P[j][k]:return False
                if Q[i][k]+Q[j][l] < max(Q[i][l]+P[j][k],P[i][l]+Q[j][k]):return False
        return True
    scanned=gap=verified=0
    residual=[]
    for s in bounds:
        cap=start|((s<<1)&mask)
        a=lows[s]
        for t in bounds:
            if s&t!=s or t&cap!=t:continue
            scanned+=1
            if a&ups[t]:continue
            gap+=1
            ic2=(s^t)&cond[s][0]==cond[s][0] and (s^t)&cond[t][1]==cond[t][1]
            if "--slow" in sys.argv:assert ic2==direct_ic2(s,t)
            if ic2:
                verified+=1
                residual.append((decode(s),decode(t)))
    assert not residual
    return len(bounds),scanned,gap,verified
