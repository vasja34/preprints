"""Independent finite checks for the list, angle, cap and area calculations."""

from fractions import Fraction
from itertools import permutations, product
from math import asin, atan, cos, fsum, log, pi, sin, sqrt
from pathlib import Path
import sys

import numpy as np
import pytest
from scipy.integrate import quad

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src/python"))
from reference import compare, entropy, labelled, probabilities, profile
from checks.allocation import allocation, check_cells, matching_root
from checks.connections import rank
from checks.tower import area


def test_finite_optimum_and_tie():
    w=[4/5,3/5]
    p=[3/4,1/4]
    order=[(i,j) for _,i,j in labelled(w,p)]
    assert order==[(1,1),(2,1),(1,2),(2,2)]
    assert [(i,j) for _,i,j in labelled(w,[16/25,9/25])]==[(1,1),(1,2),(2,1),(2,2)]
    d,f=compare(w,p)
    assert abs(f-sqrt(3)/2)<2e-15 and abs(d*d-(2-sqrt(3)))<2e-15
    alt=compare([cos(pi/12),sin(pi/12)],p)[1]
    assert abs(alt-(2+sqrt(3))/4)<1e-15 and compare(profile(2),p)[1]<alt
    assert abs(compare(w,[.5,.5])[1]-28/(25*sqrt(2)))<1e-15
    assert abs(compare([3/5,4/5],[.9,.1])[1]-3/sqrt(10))<1e-15


@pytest.mark.parametrize("w,p,r",[
    ([1],[1],[.5,.5]),([.6,.8],[.64,.36],[.75,.25]),
    ([5/13,12/13],[5/13,8/13],[1]),([.8,.6],[.4,.2,.4],[.5,.5,0]),
    ([0,1],[0,.8,.2],[1,0]),([.8,.6],[.1,.9],[0,.1,.9])])
def test_compare_by_exhaustive_permutations(w,p,r):
    m=max(len(p),len(r))
    def products(s):
        return [a*sqrt(b) for a,b in product(w,s+[0]*(m-len(s)))]
    aa,bb=products(r),products(p)
    exact=min(sqrt(fsum((x-y)**2 for x,y in zip(aa,perm,strict=True))) for perm in permutations(bb))
    d,f=compare(w,p,r)
    assert abs(d-exact)<1e-14 and abs(2-2*f-exact**2)<1e-14
    assert compare(list(reversed(w)),r,p)==pytest.approx((d,f),abs=1e-14,rel=0)


def test_complex_change_of_coordinates():
    # Compare full coefficient matrices to the diagonal optimum.
    rng=np.random.default_rng(341)
    for n in (2,3,5):
        a,b=(np.sort((lambda v:v/np.linalg.norm(v))(rng.random(n)))[::-1] for _ in range(2))
        for extra in (0,2):
            target=np.diag(np.pad(b,(0,extra)))
            for _ in range(12):
                u,v=(np.linalg.qr(rng.standard_normal((n+extra,n))+1j*rng.standard_normal((n+extra,n)))[0] for _ in range(2))
                amp=np.vdot(target,u @ np.diag(a) @ v.T)
                assert abs(amp)<=a@b+1e-14
            identity=np.eye(n+extra,n)
            assert abs(np.vdot(target,identity@np.diag(a)@identity.T)-a@b)<1e-14


def test_zero_tiny_and_moving_targets():
    assert compare(profile(1),[0,1])==(0.,1.)
    a=matching_root()
    assert .77290780478<a<.77290780479
    assert abs(entropy([a,(1-a)/2,(1-a)/2])-log(2))<2e-15
    for n in (2,3,6,55,256,4096):
        w=profile(n)
        assert w[-1]==0 and np.all(w[:-1]>=w[1:])
        assert compare(w,[1,0])[0]==0
        for t in (1e-12,1e-40,min(.5,1/log(n)),n**-2):
            d,f=compare(w,[1-t,t])
            assert d>0 and abs(f-1)<.5
            assert sqrt(2*n)*d+1e-14>=sum(w)*(sqrt(t)+sqrt(1-t)-1)
        assert compare(w,[a,(1-a)/2,(1-a)/2],[.5,.5,0])[0]>=w[0]*(sqrt(a)-1/sqrt(2))-1e-15


@pytest.mark.parametrize("p",[[],[0],[.5],[-1,2],[1.01,0],[float("nan")],[float("inf")],[[1]],[1/257]*257])
def test_invalid_areas(p):
    with pytest.raises(ValueError):
        probabilities(p)


def test_invalid_arguments():
    for n in (0,-1,False,2.0,2**22+1):
        with pytest.raises(ValueError):
            profile(n)
    for method in ("bare","typo"):
        with pytest.raises(ValueError):
            profile(2,method)
    for w in ([],[0],[1,-1],[.5,.5],[float("nan")]):
        with pytest.raises(ValueError):
            compare(w,[1])
    for columns,tolerance in ((0,0),(1,-.1),(2,1.1),(False,0)):
        with pytest.raises(ValueError):
            rank(4,columns,tolerance)
    with pytest.raises(ValueError):
        allocation([1],2.,0.)


def test_derivatives_by_difference_quotients():
    for p in ([.75,.25],[.5,.5,0],[.999,.001],[.94,.03,.02,.01]):
        for t in (-1.8,-.5,1.,47.15,126.,254.,322.75,509.6):
            eps=2e-5
            x,a=allocation(p,512,t)
            # Evaluate X(s exp(h))/s. Its derivative in h at 0 is X'(s).
            y=lambda h:np.exp(h)*allocation(p,512,t+h)[0]
            assert np.allclose(a,(y(eps)-y(-eps))/(2*eps),rtol=1e-8,atol=1e-11)
            assert abs(sum(x)-1)<1e-14 and abs(sum(a)-1)<1e-14
        assert check_cells(9,p)>=0
    q=1e-6
    assert 1+.2*(entropy([1-q,q])+log(q))<0
    assert allocation([1-q,q],512,126)[1][1]>0


def test_exact_cell_deficits():
    a,b,c,d=(Fraction(1,2),Fraction(1,4),Fraction(),Fraction(1,2))
    missing=[1-a-b,1-c-d]
    gaps=[1-a-c,1-b-d]
    add=[u*v/sum(gaps) for u,v in product(missing,gaps)]
    assert add==[Fraction(1,z) for z in (6,12,3,6)]
    assert [x+y for x,y in zip([a,b,c,d],add,strict=True)]==[Fraction(i,3) for i in (2,1,1,2)]


def test_rank_angle_and_threshold():
    d=compare(np.full(4,.5),[.5,.5])[0]
    assert abs(asin(d/2)/pi-.125)<1e-15
    for n,j in [(256,.241887),(4096,.187080),(65536,.151989)]:
        a,b,u,yes=rank(n)
        assert a < 2*sin(.05*pi) and b>a and abs(u-j)<.5e-6
        assert yes==(u<=.2)


def test_kernel_by_conditional_integration():
    # Integrate the clipped angle expression directly, including shifted breakpoints.
    for x,y in [(1,1),(4,.5),(.7,3.4),(1.7,1.24)]:
        s=x+y
        lo=abs(x-y)
        for z in np.linspace(-.3,s/2+.1,28):
            def integrand(length):
                fraction=min(1,max(0,(1+(2*z-s)/length)/2))
                return length/4*max(0,1-3*fraction)
            cuts=[u for u in [s-2*z,3*(s-2*z)] if lo<u<s]
            val=quad(integrand,lo,s,epsabs=1e-13,points=cuts)[0]
            equal=area(x,y,z,False)
            mixed=area(x,y,z,True)
            assert abs(equal-val)<2e-13
            assert -1e-13<=mixed<=equal+2e-13
    assert area(1,1,.75,False)-area(1,1,.75,True)==1/64
    assert abs((7/8-atan(1/3)/(2*pi))-.823791808825)<5e-13

def test_exact_tie_and_inverse_thresholds():
    from checks.positions import mass_logs, product_count, inverse_list, dyadic_pair, moment
    result = labelled([Fraction(24,25), Fraction(7,25)], [Fraction(576,625),Fraction(49,625)])
    assert [r[1:] for r in result[1:3]] == [(1,2),(2,1)]
    for n in [1,2,31,127]:
        for k in [1,2,3,4]:
            x = mass_logs(n,k)
            w = inverse_list(n,k)
            assert np.all(np.diff(x)>0) and abs(w@w-1)<2e-15
            for t in [-1, 0.37, 1.43, 2.075, 10]:
                observed = sum(np.count_nonzero(x-log(p)<=t) for p in [.75,.25])
                assert product_count(t,n,k,[.75,.25,0]) == observed
    for k in range(1,5):
        a,b = dyadic_pair(k)
        assert all(abs(moment(a,j)-moment(b,j))<2e-12 for j in range(k))
    for args in [(0,2),(2,0),(1.5,2),(8,17)]:
        with pytest.raises(ValueError):
            mass_logs(*args)


def test_binary_small_dimension():
    # Exhaust the matchings for two through six labels. The largest eigenvalue
    # of the symmetrized nonnegative score matrix optimizes one matching.
    for n in [1,2,3]:
        d=.001
        y=(.5+d,.5-d)
        best=0.
        for perm in permutations(range(2*n)):
            a=np.zeros((n,n))
            for i,j in enumerate(perm):
                a[i//2,j//2]+=sqrt(.5*y[j%2])
            best=max(best,np.linalg.eigvalsh((a+a.T)/2)[-1])
        charge=sum((sqrt(p)-sqrt(.5))**2 for p in y)
        bound=sqrt(charge/n)
        tuned=np.sqrt(1-2*d)**np.arange(n)
        tuned/=np.linalg.norm(tuned)
        got=compare(tuned,y,[.5,.5])[0]
        actual=sqrt(2-2*best)
        assert actual <= got + 2e-12 and abs(actual/bound-1)<.004
