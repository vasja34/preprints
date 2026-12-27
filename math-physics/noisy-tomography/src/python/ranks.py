"""Exact two-sided tests for selected Gaussian scales and a query-only floating simulator."""
from fractions import Fraction as Q
from functools import lru_cache
from math import erfc, exp, expm1, isfinite, isqrt, log, sqrt
from exact import check


def sqrt_down(x, bits=110):
    return Q(isqrt((x.numerator << (2*bits))//x.denominator), 1 << bits)


def atan_bounds(z):
    a = sum((-1)**i * z**(2*i+1)/(2*i+1) for i in range(32))
    return a, a+z**65/65


@lru_cache(maxsize=1)
def normalizer():
    # Machin's identity and two alternating arctangent series.
    p,q = atan_bounds(Q(1,5))
    u,v = atan_bounds(Q(1,239))
    lo,hi = 16*p-4*v,16*q-4*u
    return sqrt_down(1/(2*hi)),sqrt_down(1/(2*lo))+Q(1,2**110)


def phi_bounds(x, pairs=20):
    """Integrate odd and even Taylor polynomials of exp(-u) at u=t²/2."""
    x = Q(x)
    check(x >= 0 and pairs >= 1, "nonnegative argument and positive precision required")
    term = x
    total = Q(0)
    for j in range(2*pairs):
        total += term/(2*j+1)
        term *= -x*x/(2*(j+1))
    lo,hi = normalizer()
    return Q(1,2)+lo*max(0,total), min(Q(1),Q(1,2)+hi*(total+term/(4*pairs+1)))


def rank_bounds(e):
    e = Q(e)
    check(e >= 0, "negative energy")
    if not e:
        return Q(0),Q(0)
    x = sqrt_down(1/e)
    return 1-phi_bounds(x+Q(1,2**110))[1],1-phi_bounds(x)[0]


def certify_gap(r,x,epsilon):
    r,x,epsilon = map(Q,(r,x,epsilon))
    check(r > 1 and x > 0 and epsilon >= 0, "invalid inner scale")
    a,b = phi_bounds(x)
    c,d = phi_bounds(r*x)
    check(c-b > 2*epsilon, "gap not certified")
    return c-b,d-a


def certify_alternating():
    """Witness two simultaneous crossings without trusting erfc or rounded ranks."""
    f,r,x,eps,e = map(Q,('2','1.99','.68','.06','1.2'))
    certify_gap(r,x,eps)
    a,b = phi_bounds(r*x)
    cutoff = (1-b+eps,1-a+eps)
    out = []
    for k in range(4):
        price = (f/r)**(2*k)
        lo,hi = rank_bounds(e/(price*(r*x)**2))
        delta = eps*(-1)**k
        check(lo+delta > cutoff[1] if k%2 == 0 else hi+delta < cutoff[0], "decision inconclusive")
        out.append((lo+delta,hi+delta))
    return cutoff, out


def tail(e):
    check(isfinite(e) and e >= 0, "nonnegative finite energy required")
    return 0.0 if not e else 0.5*erfc(1/sqrt(2*e))


def setting(f,eps,inner=None):
    f,eps = float(f),float(eps)
    check(isfinite(f) and 1 < f and 0 <= eps < .25, "invalid factor or error")
    x = sqrt(2*log(f)/expm1(2*log(f)))
    r = (1+f)/2
    if inner is None:
        for _ in range(54):
            if (erfc(x/sqrt(2))-erfc(r*x/sqrt(2)))/2 > 2*eps:
                break
            r = (r+f)/2
    else:
        r,x = map(float,inner)
    check(1 < r < f and x > 0, "no resolvable inner scale")
    # Accept only when the binary rational choices actually have a strict gap.
    certify_gap(r,x,eps)
    return r,x,(f/r)**2,erfc(r*x/sqrt(2))/2+eps


def calibrate(query, f, eps, *, band=None, max_calls=256, inner=None):
    """query(scale) returns a reported rank, never an energy. Simulation in binary64."""
    r,x,q,h = setting(f,eps,inner)
    calls = []
    def high(a):
        check(len(calls) < max_calls, "call budget exhausted")
        check(isfinite(a) and a > 0, "scale outside numerical range")
        scale = 1/(r*x*sqrt(a))
        check(isfinite(scale) and scale > 0, "label outside numerical range")
        b = query(scale)
        check(isfinite(b) and -eps <= b <= .5+eps, "invalid rank report")
        calls.append((a, b, b>h))
        return b>h
    if band is not None:
        a,b = band
        check(0 < a <= b and isfinite(b), "invalid band")
        n = 1
        while r*r*q**n*a < b:
            n *= 2
        # Invariant [a, a*r²*q^n]. Every decision halves the integer exponent.
        while n > 1:
            n //= 2
            t = a*q**n
            if high(t):
                a = t
        return f*a,calls
    answers = {0:high(1)}
    for j in range(1,max_calls):
        answers[-j] = high(q**(-j))
        answers[j] = high(q**j)
        for k in (-j,j-1):
            if answers[k] and not answers[k+1]:
                return f*q**k,calls
    raise ValueError("call budget exhausted")

def rational_scan(query, f, r, x, eps, cutoff, max_radius):
    """Exact rational inputs and replies. A rational cut inside the open decision overlap."""
    f,r,x,eps,cutoff = map(Q,(f,r,x,eps,cutoff))
    check(f > r > 1 and x > 0 and eps >= 0, "invalid scales")
    check(1-phi_bounds(r*x)[0]+eps < cutoff < 1-phi_bounds(x)[1]-eps,
          "uncertified cutoff")
    seen, calls = {}, []
    for j in range(max_radius+1):
        for k in ((0,) if j == 0 else (-j,j)):
            scale = (r/f)**k/(r*x)
            b = Q(query(scale))
            check(-eps <= b <= Q(1,2)+eps, "invalid rank report")
            seen[k] = b > cutoff
            calls.append((k,scale,b,seen[k]))
        if j:
            for k in (-j,j-1):
                if seen[k] and not seen[k+1]:
                    return f*(f/r)**(2*k),calls
    raise ValueError("scale budget exhausted")


# Displayed reports in thousandths. Reconstruct with the hidden column covered.
CARDS = ((252,309,187),(67,130,23,199,4),(271,324,208,366,139))


def decode_cards():
    results = []
    for answers in CARDS:
        replies = iter(answers)
        estimate,calls = rational_scan(lambda scale: Q(next(replies),1000),
            2, Q(3,2), Q(2,3), Q(1,32), Q(19,100), 2)
        check(next(replies,None) is None, "unused reply")
        results.append((estimate,calls))
    return results


def score_cards(results):
    """Only this audit sees the benchmark truth. Bound every reported rank by fractions."""
    energies = (Q(9,4),Q(4,9),Q(97,36))
    for (est,calls),e in zip(results, energies, strict=True):
        check(e <= 2*est and est <= 2*e, "factor failure")
        for k,s,b,decision in calls:
            a,c = rank_bounds(s*s*e)
            check(b-Q(1,32) <= a <= c <= b+Q(1,32), f"report at {k}")
            check((b > Q(19,100)) == decision, "decision")
    return sum(len(calls) for _,calls in results)
