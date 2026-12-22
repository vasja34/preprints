"""Pointwise checks of the capped length rule and finite cell completion."""
from math import cos, fsum, log, pi, sin, sqrt
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import brentq

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from reference import compare, entropy, probabilities, profile


def allocation(p, span, t):
    """Return cumulative fractions and densities. Use one-sided slopes at corners."""
    p = probabilities(p)
    if not np.isfinite(span) or span <= 2 or not np.isfinite(t):
        raise ValueError("invalid log coordinate")
    h = np.array([-log(x) if x else 0 for x in p])
    D = min(t+2, span-2-t)
    if D <= 1:
        return p,p
    slope = 1 if t+2 < span/2 else -1
    chi = min(D-1,1)
    dchi = slope if D < 2 else 0
    b = np.minimum(h,D/64)
    db = (h > D/64)*slope/64
    angle = pi*(t+2)/span
    ratio = (pi/span)*cos(angle)/sin(angle)
    dr = -(pi/span/sin(angle))**2
    u = 2*chi*ratio*(p@b-b)
    du = 2*((dchi*ratio+chi*dr)*(p@b-b)+chi*ratio*(p@db-db))
    return p*(1+u),p*(1+u+du)


def check_cells(n,p):
    """Integrate the branch derivative over each cut by endpoint differences."""
    p = probabilities(p)
    p = p[p > 0]
    size = n*len(p)
    plan = np.zeros((size,size))
    for j in range(len(p)):
        def location(s):
            return s * allocation(p,log(n)+2,log(s))[0][j] if s else 0.0
        edges = np.array([location(i) for i in range(n+1)])
        for i,(a,b) in enumerate(zip(edges[:-1],edges[1:], strict=True)):
            for k in range(n):
                plan[i,j*n+k] = max(0,min(k+1,b)-max(k,a))
    u = 1-plan.sum(axis=1)
    v = 1-plan.sum(axis=0)
    assert min(u.min(),v.min()) >= -1e-13
    if u.sum() > 1e-12:
        plan += np.outer(u,v)/u.sum()
    assert np.max(abs(plan.sum(axis=0)-1)) < 1e-12
    assert np.max(abs(plan.sum(axis=1)-1)) < 1e-12
    w = profile(n)
    cost = np.sum(plan*(np.pad(w,(0,size-n))[:,None]-np.kron(np.sqrt(p),w))**2)
    assert compare(w,p)[0]**2 <= cost+1e-12
    return cost


def matching_root():
    return brentq(lambda t: entropy([t,(1-t)/2,(1-t)/2])-log(2),.5,1,xtol=1e-15)


def stress():
    for p in ([1,0],[.75,.25],[.94,.03,.02,.01],[1,1e-200],[1-1e-12,1e-12]):
        check_cells(11,p)
        for span in (6,32,256,512,2048):
            for t in np.linspace(-2,span-2,81):
                x,dx = allocation(p,span,t)
                assert abs(fsum(x)-1)<2e-14 and abs(fsum(dx)-1)<2e-14
                assert np.all(dx >= np.multiply(p,.5)) and np.all(dx <= np.multiply(p,1.5))
    a=matching_root()
    r,p=[.5,.5,0],[a,(1-a)/2,(1-a)/2]
    print("equal-entropy root",f"{a:.12f}")
    for k in (8,12,16,20):
        n=2**k
        w=profile(n)
        d,_=compare(w,p,r)
        assert d>=w[0]*(sqrt(a)-sqrt(.5))-1e-14
        print(f"n={n} matched d={d:.9f} scaled={d*log(n)**1.5:.8f}")
        for eps in (0,n**-2,1/log(n),1/sqrt(log(n)),1e-12):
            d,f=compare(w,[1-eps,eps])
            print(f"  probability={eps:.9g} d={d:.9g} F={f:.12g}")
    x,dx=allocation([.75,.25],512,126)
    print("lengths",*x,"derivatives",*dx)


if __name__=="__main__":
    stress()
