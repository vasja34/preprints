"""Check the printed intermediate counts before specialization to a field.

Use Z[s]/(s²-d) as pairs of integers. A hit has a pivot invertible after
every specialization with prime > 7. For a miss use the gcd of norms of
all six minors. No sample of primes is needed for this test.
"""
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src/python'))
from reference import configuration


def safe(n):
    if not n:
        return False
    for f in (2,3,5,7):
        while n%f == 0:
            n //= f
    return abs(n)==1


def conj(x):
    return (x[0], *(-t for t in x[1:]))


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def test_integral_certificate():
    expected={3:([1,4,64,16,24,24],4),5:([16,16,256,64,64,64],3),
              -7:([4,16,64,32,16,32],2)}
    for d,(norms,count) in expected.items():
        class R(tuple):
            def __new__(cls,a,b=0):
                return tuple.__new__(cls,(a,b))

            def __add__(x,y):
                return R(x[0]+y[0],x[1]+y[1])

            def __radd__(x,n):
                return R(n)+x

            def __rsub__(x,n):
                return R(n)-x

            def __neg__(x):
                return R(-x[0],-x[1])

            def __sub__(x,y):
                return x+-y

            def __mul__(x,y):
                return R(x[0]*y[0]+d*x[1]*y[1],x[0]*y[1]+x[1]*y[0])

            def norm(x):
                return x[0]**2-d*x[1]**2

        H=[tuple(map(R,v)) for v in product((-1,0,1),repeat=4)
           if sum(t*t for t in v) in (1,2,4) and next(t for t in v if t)>0]
        assert len(H)==24
        I=(R(1),R(0),R(0),R(0))
        def same(x,h):
            minors=[x[i]*h[j]-x[j]*h[i] for i,j in combinations(range(4),2)]
            if all(z==R(0) for z in minors):
                j=next(i for i,t in enumerate(h) if t!=R(0))
                assert safe(x[j].norm()) and safe(h[j].norm())
                return True
            assert safe(gcd(*(m.norm() for m in minors)))
            return False

        def hit(w,i):
            z=mul(conj(target[i]),mul(w,source[i]))
            return any(same(z,h) for h in H)

        labels=configuration(d,R(0,1))
        # Each table entry is affine in s. Convert its constant terms too.
        labels=[tuple(v if isinstance(v,R) else R(v) for v in q) for q in labels]
        a,b,c,t,u,v=labels
        assert [mul(conj(q),q)[0].norm() for q in labels]==norms
        assert all(map(safe,norms))
        source=(v,u,t,I)
        target=(mul(a,v),u,t,I)
        for j,w in enumerate((I,a,b,c)):
            for i in range(4):
                assert hit(w,i) == (i!=j)
        remaining=H
        for i,n in ((3,24),(2,count),(1,1),(0,0)):
            remaining=[h for h in remaining if hit(h,i)]
            assert len(remaining)==n
