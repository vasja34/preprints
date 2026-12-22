"""Check the nearest pair exactly at 41, then approximate small minima independently."""
import cmath
from itertools import combinations
from math import fsum, pi, sin, sqrt
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import tomography as program


def test_closest_pair_of_the_paper():
    # At depth two the two complexes differ by
    # 41 z^35 (1 + z^848)(1 - z^41).  Here 2*848 = q + 15.
    for a,b,i,j in [(1559,1518,883,35),(739,575,924,76)]:
        w=program.observe(41,2,a,b,13)
        assert [(t,x) for t,x in enumerate(w) if x] == [(j,41),(i,41)]
        assert i-j==848 and 2*(i-j)==1681+15
        result, _, _, heights, _=program.decode(41,2,1,1,13,w)
        assert result==(a,b) and heights==(i,j)
    assert round(164*sin(pi/41)*sin(15*pi/3362),6)==0.175960


@pytest.mark.parametrize("p,e,a,b,m,scale",[
    (5,2,2,1,1,1),(5,3,2,1,6,1),(5,3,2,4,2,2),
    (7,2,0,3,2,3),(7,3,0,3,10,1),(11,2,0,1,3,7)])
def test_minimum_in_one_embedding(p,e,a,b,m,scale):
    # Direct sum, no elimination of reference positions and no recovery.
    q=p**e
    marks=[scale*(y-m*x)%p for x in range(p) for y in range(p)
           if (y*y-x**3-a*x-b)%p==0 and (3*x*x+a-2*m*y)%p==0]
    assert len(marks)==2
    d=2*(marks[0]-marks[1])%p
    d=min(d,p-d)
    expected=4*sqrt(q)*sin(pi*p/q)*sin(pi*d/(2*q))
    roots=[[] for _ in range(q)]
    for y in range(q):
        roots[y*y%q].append(y)
    phase=[cmath.exp(2j*pi*j/q) for j in range(q)]
    sums=[]
    for A in range(a,q,p):
        for B in range(b,q,p):
            terms=[phase[scale*(y-m*x)%q] for x in range(q)
                   for y in roots[(x**3+A*x+B)%q]]
            sums.append(complex(fsum(z.real for z in terms),fsum(z.imag for z in terms)))
    assert len(sums)==(q//p)**2
    actual=min(abs(z-w) for z,w in combinations(sums,2))
    assert abs(actual-expected)<1e-10


def test_two_marks_with_an_extra_flex_do_not_suffice_for_the_distance_formula():
    # A pair of marks can still be used to decode.  The third contact at
    # (2,4) invalidates the two-polygon formula even at the first depth.
    contacts={(x,y,(3*x-1)%5) for x in range(5) for y in range(5)
              if (x**3+x+1-y*y)%5==0 and (3*x*x+1-2*y)%5==0}
    assert contacts=={(3,4,3),(4,2,1),(2,4,0)}
    def direct(A):
        return sum(cmath.exp(2j*pi*((y-x)%25)/25)
                   for x in range(25) for y in range(25)
                   if (x**3+A*x+21-y*y)%25==0)
    distance=abs(direct(6)-direct(11))
    predicted=20*sin(pi/5)*sin(pi/50)
    assert .421 < distance < .422 < .738 < predicted < .739
