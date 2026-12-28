"""Two lags, all signs, both directions of prediction, and altered rules."""
import importlib.util
from pathlib import Path
import pytest

spec = importlib.util.spec_from_file_location(
    "neighbours", Path(__file__).resolve().parents[1] / "src/python/reference.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def test_walks():
    assert [len(list(r.paths(n))) for n in (0,1,2,4,8,10)] == [1,1,2,9,323,2188]
    assert r.match(r.arch(4,.3)) == [(1,4)]
    assert r.match(r.arch(4,.1)) == [(2,3)]
    assert r.match([0,1,2,2,1,0]) == [(1,4),(2,5)]
    for path in ([0,2,1,1,0],[0,1,2],[0,-1,0]):
        with pytest.raises(ValueError):
            r.match(path)


def test_repair():
    g,d,p,c=r.band(1/64,.16)
    assert g==pytest.approx(.004945177966,abs=2e-10)
    assert d==pytest.approx(.01745901794,abs=2e-10)
    assert g/9>.00054 and d/(2*r.sqrt(5)+2.5*r.sqrt(2))>.002
    assert [round(x*1e6) for x in p]==[278062,445913,194151]
    assert [round(x*1e6) for x in c]==[90078,206989,3311,153740]


def test_band():
    assert [r.band(1/64,h)[0]>0 for h in (0,.08,.16,.32)]==[False,True,True,False]
    t=1/64
    h=r.best(t)
    assert .15<h<.17
    assert r.band(t,h)[0]>=max(r.band(t,x/100)[0] for x in range(33))


def test_prediction():
    x,c=r.peak(.25)
    assert abs(x-10.439048984)<.00001 and abs(c-2.41735125)<1e-7
    for t in [.25,1,2,4]:
        assert r.forecast(t,0)==pytest.approx(r.sqrt(t))
        assert r.forecast(t,3)*r.forecast(1/t,3*t)==pytest.approx(1)
    assert r.forecast(.25,10.44)>2>r.forecast(.25,1)


def test_domain():
    for fn,args in [(r.band,(0,.16)),(r.band,(1,.16)),(r.band,(.1,-1)),(r.arch,(0,.4)),
                    (r.arch,(4,1)),(r.forecast,(-1,1)),(r.peak,(1,)),(r.F,(-1,))]:
        with pytest.raises(ValueError):
            fn(*args)


# An independent integer enclosure for the four-time margins.
# Each endpoint is an integer number of units of 10^(-21).
from math import isqrt

SCALE = 10**21


class Enclosure:
    def __init__(self,a,b=None):
        self.lo = a
        self.hi = a if b is None else b
        assert self.lo <= self.hi

    @staticmethod
    def of(x):
        if isinstance(x,Enclosure):
            return x
        assert isinstance(x,int)
        return Enclosure(x*SCALE)

    def __neg__(self):
        return Enclosure(-self.hi,-self.lo)

    def __add__(self,other):
        q=self.of(other)
        return Enclosure(self.lo+q.lo,self.hi+q.hi)

    __radd__=__add__

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return -self+other

    def __mul__(self,other):
        q=self.of(other)
        terms=[a*b for a in (self.lo,self.hi) for b in (q.lo,q.hi)]
        return Enclosure(min(terms)//SCALE,-((-max(terms))//SCALE))

    __rmul__=__mul__

    def __truediv__(self,other):
        q=self.of(other)
        assert q.lo>0
        return self*Enclosure(SCALE**2//q.hi,-((-SCALE**2)//q.lo))

    def __rtruediv__(self,other):
        return self.of(other)/self

    def root(self):
        return Enclosure(isqrt(self.lo*SCALE),isqrt(self.hi*SCALE)+1)

    def between(self,a,b,units):
        assert a*SCALE < self.lo*units and self.hi*units < b*SCALE


def series(x,angle=False):
    """Bracket one integral and the underlying exponential by odd/even partial sums."""
    assert x.lo>=0 and x.hi*100 <= (71 if angle else 129)*SCALE
    factor=-x*x if angle else -x*x/2
    d=total=Enclosure.of(1)
    area=x
    for i in range(1,65 if angle else 17):
        d=d*factor if angle else d*factor/i
        prior,previous=total,area
        total=total+d
        area=area+x*d/(2*i+1)
    return Enclosure(prior.lo,total.hi),Enclosure(previous.lo,area.hi)


def test_integer_enclosure():
    one=Enclosure.of(1)
    angle=lambda x:series(x,True)[1]
    pi=16*angle(one/5)-4*angle(one/239)
    pi.between(314159265358979,314159265358980,10**14)
    t,h,n=one/64,4*one/25,4096
    scales=[(2*one).root(),t.root(),one]
    norm=(2*pi).root()
    debit=(angle((t/2).root())+angle((one/2).root())-angle(((1-t)/(2+t)).root()))/(2*pi)
    debit.between(1491192,1491196,10**8)
    mid=Enclosure.of(0)
    for j in range(n):
        x=h*(2*j+1)/(2*n)
        parts=[series(x/s) for s in scales]
        bracket=one/2-sum(v[1] for v in parts)/norm
        mid=mid+parts[0][0]*bracket
    mid=mid*h/(n*pi.root())
    mid.between(1985710,1985713,10**8)
    certified=mid-debit-10*h*h/(4*n)
    assert certified.lo*10000>49*SCALE
    excess=(2/pi).root()*(scales[0]+(scales[1]+1+(1-t).root())/2)-2*h
    for s in scales:
        density,area=series(h/s)
        excess=excess-2*(s*density/norm-h*(one/2-area/norm))
    excess.between(17458,17460,10**6)
