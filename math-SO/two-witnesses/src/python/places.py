"""Reconstruct the action from four lifts. Evaluate words on the two basis inputs."""
import csv
from math import gcd
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction
ROOT=Path(__file__).resolve().parents[1] / 'data'
LEVELS=(1,2,3,6)
one=((1,0),(0,1))

def compare(name,rows):
    with (ROOT/(name+'.csv')).open() as f:
        reader=csv.reader(f)
        header=next(reader)
        table=list(reader)
    assert all(len(r)==len(header) for r in table)
    assert table==[list(map(str,r)) for r in rows],name
    print('PASS',name,len(rows),'rows from generated actions on basis inputs')

def run(m,t):
    a,b,c,d=m
    x,y=t
    return a*x+b*y,c*x+d*y

def images(s,q):
    identity=(1,0,0,1)
    basis=[identity,(0,-1,1,3),(s,0,0,0),(0,s,0,0)]
    orbit={(0,0,0,0)}
    for g in basis:
        orbit={tuple((a+n*b)%q for a,b in zip(t,g)) for n in range(q)for t in orbit}
    return sorted(orbit)

def equation(h,name):
    for t in one:
        u=run(h,t)
        v=run(h,u)
        for i in range(2):
            yield v[i]+t[i]+(u[i] if name=='U' else 0)

def getroots(family,q,name):
    return [h for h in family if all(x%q==0 for x in equation(h,name))]

def residue(v,q):
    return tuple(x%q for x in v)

def scalar(h,p):
    return all(residue(run(h,t),p)==residue([h[0]*x for x in t],p)for t in one)

def check():
    single=[]
    lists=[]
    counts=[]
    flags=[]
    actual={}
    for s in LEVELS:
        family=images(s,6)
        assert len(family)==6**4//s**2
        for t in product(range(6),repeat=2):
            count=Counter(residue(run(h,t),6) for h in family)
            step=gcd(*t,6)
            assert set(count)==set(product(range(0,6,step),repeat=2))
            density={r:Fraction(n,len(family))for r,n in count.items()}
            assert set(density.values())=={Fraction(1,len(count))}
            if s==1:actual[t]=density
            else:assert actual[t]==density
            bits=sum(1<<(6*x+y)for x,y in count)
            single.append((s,*t,len(count),count[(0,0)],bits))
        for q in [2,4,3,9]:
            original=images(s,q)
            p=3 if q%3==0 else 2
            for name in ['Q','U']:
                roots=getroots(original,q,name)
                counts.append((s,q,name,len(original),len(roots),sum(scalar(h,p)for h in roots)))
                lists.extend((s,q,name,*h,int(scalar(h,p)))for h in roots)
                if name=='Q' and p==2 and s%2==0:assert len(roots)==int(q==2)
                if name=='U' and p==3 and s%3==0:assert len(roots)==int(q==3)
        for h,name,win in [((0,-1,1,0),'Q',s%2!=0),((0,-1,1,-1),'U',s%3!=0)]:
            assert all(v==0 for v in equation(h,name))
            assert (residue(h,6) in family)==win
        small=images(s,2)
        for j,h in product(getroots(small,2,'Q'),getroots(small,2,'U')):
            ok=all(residue(run(j,run(h,t)),2)==residue(run(h,run(j,t)),2) for t in one)
            assert ok==scalar(j,2)
            def encode(v):
                return int(''.join(map(str,v)),2)
            flags.append((s,encode(j),encode(h),int(scalar(j,2)),int(ok)))
    compare('oneplace',single)
    compare('polynomials',counts)
    compare('rootlist',lists)
    compare('simultaneous',flags)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check()
