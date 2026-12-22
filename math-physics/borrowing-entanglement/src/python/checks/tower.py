"""Numerical checks of the two kernel expectations in Appendix B."""
from math import atan, cos, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.special import roots_legendre


def area(x,y,z,mixed):
    a,b = sorted((x,y))
    if z <= 0:
        return x*y/2
    if z >= (x+y)/2:
        return 0.
    base = x*y/2 - .75*(z*z-max(z-a,0)**2)
    if mixed:
        return base + .75*max(5*z-2*(x+y),0)**2 if z<b/3+a/2 else 0.
    return base + .25*(max(3*z-x-y,0)**2 - max(3*z-b-2*a,0)**2)


def adaptive(mixed):
    # Divide both lengths and the Gaussian by the joint six-dimensional radius.
    def outer(theta):
        x,y = cos(theta),2*sin(theta)
        a,b = sorted((x,y))
        s=x+y
        def integrand(g):
            z=(s+sqrt(5)*g)/2
            return (1-2*area(x,y,z,mixed)/(x*y))*15/16/(1+g*g)**3.5
        cuts = sorted(set((2*z-s)/sqrt(5) for z in [0,s/3,2*s/5,b/3+a/2,(b+2*a)/3,a,s/2]))
        rank = quad(integrand,cuts[0],0,points=cuts[1:-1],epsabs=1e-13)[0] + .5
        return 16/pi*sin(theta)**2*cos(theta)**2*rank
    return quad(outer,0,pi/2,epsabs=1e-12,epsrel=1e-12,
                points=[atan(z/2) for z in (1,1.5,2/3,2,.5)])[0]


def spherical(mixed,n):
    # A separate fixed grid in direction cosine, no adaptive breakpoints.
    v,w = roots_legendre(n)
    total=0.
    for t,k in zip((v+1)*pi/4,w*pi/4,strict=True):
        x,y=cos(t),2*sin(t)
        z=(x+y+sqrt(5)*v/np.sqrt(1-v*v))/2
        a=np.array([area(x,y,h,mixed) for h in z])
        total+=16/pi*sin(t)**2*cos(t)**2*k*np.dot(w*15/16*(1-v*v)**2,1-2*a/(x*y))
    return total


def check():
    assert area(1,1,.75,False)-area(1,1,.75,True)==1/64
    equal,mixed=(adaptive(b) for b in (False,True))
    assert abs(equal-(7/8-atan(1/3)/(2*pi)))<5e-12
    assert abs(mixed-.827426597185)<5e-12
    print(f"mixed={mixed:.12f} equal={equal:.12f} gap={mixed-equal:.12f}")
    return equal,mixed


if __name__=="__main__":
    check()
