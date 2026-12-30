"""Independent, full-row controls on both signs and the compressed law table."""
from csv import reader
from itertools import product
from pathlib import Path
from math import prod

ROOT = Path(__file__).resolve().parent / "tables"
PRIMES = [2,3,5,7,11,13,17,19]

def rows(name,columns):
    with (ROOT/(name+'.csv')).open() as f:
        it=reader(f)
        assert next(it)==columns.split()
        for row in it:
            yield tuple(map(int,row))

def labels(p):
    if p==2:
        return 3,5
    nonres=set(range(p))-{x*x%p for x in range(p)}
    r=min(z for z in range(1,8*p+1,8) if z%p in nonres)
    return r,r+p

def value(p,t):
    r,s=labels(p)
    return prod(t*t-a for a in (p,r,p*r,s,p*s))

def actual(p,k,d,t,x):
    r,s=labels(p)
    assert x and x%d==0
    X=x//d
    Y=t*X
    def repeat(a,n):
        return a**n*d**(n-1)
    result=d**4*prod(repeat(Y,2)-a*repeat(X,2) for a in (p,r,p*r,s,p*s))
    assert repeat(result,k)==p**(2*k+1)*repeat(X,10*k+1)

def local():
    count=0
    for (p,t),data in zip(((p,t) for p in PRIMES for t in range(p*p)),
            rows('local','p r s t order'),strict=True):
        r,s=labels(p)
        u=value(p,t)
        assert u and u%p**4!=0
        j=max(i for i in range(4) if u%p**i==0)
        assert data==(p,r,s,t,j)
        assert t%p or j==3
        count+=1
    print('PASS local',count,'ordered values, five factors and cap')
    total=yes=0
    for (p,k,d),data in zip(product(PRIMES,range(1,4),range(1,49)),
            rows('solutions','p k d m t order success'),strict=True):
        m=d
        while m%p==0:
            m//=p
        t=next(j for j in range(0,p*m,p) if value(p,j)%m==0)
        x,rem=divmod(value(p,t)**k,p**(2*k+1))
        assert x and rem==0 and (x%d==0)==(d%p**k!=0)
        assert data==(p,k,d,m,t,3,int(x%d==0))
        if x%d==0:
            actual(p,k,d,t,x)
            actual(p,k,-d,t,x)
            yes+=1
        else:
            assert d%p**k==0 and (p**(2*k+1)*d)%p**(3*k+1)==0
        total+=1
    print('PASS solutions',total,yes,'successful in both directions,',total-yes,'obstructed')

def classes():
    def group(n):
        return [j for j in range(1,7) if (n>>(j-1))&1]
    a=b=c=0
    for (src,dst),row in zip(product(range(1,64),repeat=2),
            rows('classes','source target existential universal fail_e fail_u principal_only'),strict=True):
        S,T=map(group,(src,dst))
        e=next((t for t in T if not any(s%t==0 for s in S)),0)
        u=next((t for t in T if not any(t%s==0 for s in S)),0)
        old=all(not all(h%s==0 for s in S) or all(h%t==0 for t in T) for h in range(1,7))
        assert row==(src,dst,int(not e),int(not u),e,u,int(old)),(row,e,u)
        a+=1
        b+=int(bool(e)!=bool(u))
        c+=int(old and e>0)
    print('PASS classes',a,b,'opposite verdicts,',c,'false positives with six principal tests alone')

def profiles():
    count=diff=0
    for (m,b),row in zip(product(range(128),[1,2]),
            rows('profiles','selection threshold profiles'),strict=True):
        sets=[[q for i,q in enumerate(PRIMES[:7]) if (m>>i)&1 and ((i+1)>>j)&1] for j in range(3)]
        result={sum(1<<j for j,L in enumerate(sets) if any(h%d==0 for h in L)) for d in range(b,19)}
        mask=sum(1<<z for z in result)
        assert row==(m,b,mask)
        if b==2:
            assert mask==2*m+1
        diff+=int(mask!=2*m+1)
        count+=1
    print('PASS profiles',count,diff,'extra profiles at the unit threshold')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    classes()
    local()
    profiles()
