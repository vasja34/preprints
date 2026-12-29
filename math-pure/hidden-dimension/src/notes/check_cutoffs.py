#!/usr/bin/env python3
"""Exact checks for the individual-corner proof in combinatorics.md.

Requires Python 3 and its standard library. Run without -O.
No files are read or written. The optional argument sets the grid limit (12).
"""
from collections import Counter
import sys

# First index is Y = y / U. Second index is the quotient W / h0.
# Pairs are (h/U, Gamma/U). Gamma=0 means no additional slot.
SMALL = {
    1: dict(enumerate([(4,0),(8,0),(3,7),(14,0),(16,0),(4,0),
                       (4,14),(3,16),(28,0)],2)),
    3: dict(enumerate([(8,0),(12,0),(15,0),(16,0),(7,0),(24,0),
                       (24,0),(30,0),(32,0),(12,0),(12,0),(14,0),
                       (15,0),(48,0),(48,0),(7,30),(56,0),(60,0)],4)),
    7: dict(enumerate([(16,0),(28,0),(32,0),(6,0),(48,0),(56,0)],4))
}

def pow2(a):
    return a > 0 and not (a & (a-1))

def cap(a):
    if a == 0:
        return 0
    assert a > 0
    c = 1 << a.bit_length()
    assert pow2(c-a), ('not a loss', a)
    return c

def install(S, tokens):
    """Explicit descending slot test, independently of the capacity sum."""
    slots = Counter({S:1})
    req = Counter()
    out = Counter()
    for a,count in tokens.items():
        if not a or not count:
            continue
        assert count > 0
        c = cap(a)
        assert c <= S
        req[c] += count
        if c-a > 1:  # A vacancy creates no child slots.
            # Each slot of the surviving child has half its dyadic capacity.
            out[(c-a)//2] += 2*count
    # out represents all nonadjacent children. Their slots are strictly lower.
    slots.update(out)
    v = S
    while v > 1:
        assert slots[v] >= req[v], (S, tokens, v, slots[v], req[v])
        slots[v//2] += 2*(slots[v]-req[v])
        v //= 2

def mir(S, W, q, U, h, Gamma=0):
    """Check the pair price gap and the two exact small trees."""
    x, y, z, t = q//2-2*U, q//2-U, q-2*U, q-U
    assert x>=0 and W>=t and W<S
    k,r = divmod(W-Gamma,h)
    assert h>=2 and k>=1 and r>0, (W,Gamma,h)
    assert not Gamma or (Gamma>t and Gamma >= (k+1)*h), (S,W,q,U,k,h,Gamma,t)
    def scaled_price(a):
        b,s = divmod(a,h)
        return b*r+min(r,s)
    diff = scaled_price(x)+scaled_price(t)-scaled_price(y)-scaled_price(z)
    assert diff != 0, (S,W,q,U,h,Gamma)
    high = (x,t) if diff>0 else (y,z)
    caps = []
    for a in high:
        b,s = divmod(a,h)
        assert b <= k and a > 0
        tok = Counter({a:1})
        if Gamma:
            tok[Gamma] += 1
        tok[h] += k-b
        tok[1] += max(0,r-s)
        used = sum(cap(p)*c for p,c in tok.items())
        assert used<=S, (S,W,q,U,h,Gamma,used)
        assert W <= sum(p*c for p,c in tok.items()) < S
        assert sum(((k+1)*r if p==Gamma else scaled_price(p))*c
                   for p,c in tok.items()) == (1+bool(Gamma))*(k+1)*r
        install(S,tok)
        caps.append(used)
    return k,r,diff,*caps

def choose(S,W,q,U):
    Y = q//(2*U)-1
    y, t = Y*U, q-U
    h0 = y if Y>1 else t
    if W % h0:
        return h0,0,'ordinary'
    P = 1 << (W.bit_length()-1)
    if P >= (4 if Y>=7 else 8)*t:
        if W>2*P-h0:
            G=3*P//2 if Y>=7 else 7*P//4
        elif W>=P+t:
            G=P
        elif Y>=7:
            G=3*P//4
        else:
            G=7*P//8
        return h0,G,'lift'
    a=W//h0
    if Y in SMALL:
        h,G=SMALL[Y][a]
        return h*U,G*U,'finite'
    M=Y+1
    h={4:2*M,5:4*Y,6:4*M,7:3*M//2,8:6*M}[a]
    return h*U,0,'family'

def finite_checks():
    total=0
    for Y,vals in SMALL.items():
        q=2*(Y+1)
        h0=3 if Y==1 else Y
        t=q-1
        limit=(4 if Y>=7 else 8)*t
        expected=set(a for a in range((2 if Y==1 else 4),2*limit//h0+1)
                     if 1 << ((a*h0).bit_length()-1) < limit)
        assert set(vals)==expected
        for a,(h,G) in vals.items():
            W=a*h0
            S=1<<(2*W-1).bit_length()
            assert choose(S,W,q,1)==(h,G,'finite')
            mir(S,W,q,1,h,G)
            total+=1
    assert total==33
    print('Finite table, exact period and slot checks:',total)
    total=0
    for b in range(4,81):
        M=1<<b
        Y=M-1
        q=2*M
        expected={
            4:(1,2*Y-2,-1,7*M-6,6*M),
            5:(1,Y,-1,5*M,6*M),
            6:(1,2*Y-4,-1,11*M-10,10*M),
            7:(4,Y-6,1,9*M,9*M-12),
            8:(1,2*Y-6,-1,11*M-14,10*M)
        }
        for a,val in expected.items():
            W=a*Y
            S=1<<(2*W-1).bit_length()
            h,G,kind=choose(S,W,q,1)
            assert kind=='family'
            assert mir(S,W,q,1,h,G)==val
            total+=1
    print('Five symbolic families, sampled powers of two:',total)

def one_case(n,i,j,K):
    S,q,U=1<<(n-1),1<<j,1<<i
    H=K-1
    W=S-H
    x,y,t=q//2-2*U,q//2-U,q-U
    if W<=x:
        return 'invisible'
    if W==3*y and (S>=4*q or (x==0 and S>=2*q)):
        return 'exception'
    if H<q//2+2*U:
        if H<=U:
            if H==2:
                return 'tiny'
            u=1<<((H-1).bit_length()-1)
            assert 2<=u<U and u<H<=2*u
            q,U=q*u//U,u
        assert q//2-2*U < q-H < q-U
        return 'early-two-tree'
    if H<q:
        assert S>=2*q and x>0
        if 2*q-H==3*y:
            assert H==q//2+3*U and q>=8*U
            return 'lower-level'
        mir(2*q,2*q-H,q,U,y)
        return 'over-half'
    A=1<<H.bit_length()
    assert 2*q<=A<=S
    W=A-H
    if W==3*y:
        assert A<S and (A>=4*q or (x==0 and A>=2*q))
        h=y if x else t
        mir(2*A,A+W,q,U,h)
        return 'lift-exception'
    if W<=x:
        # The original upper levels must be retained to make room for a loss.
        assert A<S
        h,G,kind=choose(2*A,A+W,q,U)
        mir(2*A,A+W,q,U,h,G)
        return 'lift-small'
    if W<t:
        return 'two-tree'
    h,G,kind=choose(A,W,q,U)
    mir(A,W,q,U,h,G)
    return kind

def check_grids(limit):
    counts=Counter()
    for n in range(3,limit+1):
        S=1<<(n-1)
        for K in range(3,S+1):
            widths=[]
            for i in range(n-2):
                for j in range(i+2,n):
                    status=one_case(n,i,j,K)
                    counts[status]+=1
                    if status not in ('invisible','exception'):
                        widths.append(j-i)
            assert max(widths)==min(n-1,(S-K+2).bit_length())
    print('Grid reductions and priced witnesses through n =',limit,
          'cases =',sum(counts.values()))
    print(dict(sorted(counts.items())))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    # Loss 4 in a slot of capacity 8 leaves two slots of capacity 2.
    install(8, {4:1, 1:2})
    try:
        install(8, {4:1, 2:1})
    except AssertionError as err:
        assert err.args == ((8, {4:1, 2:1}, 4, 0, 1),), err.args
    else:
        raise AssertionError("Allowed a slot of capacity 4 after a skip to capacity 2")
    finite_checks()
    check_grids(int(sys.argv[1]) if len(sys.argv)>1 else 12)
