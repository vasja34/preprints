"""Exact classroom calculations. Group operations use quaternion lines modulo p."""
from argparse import ArgumentParser
from itertools import product
from math import isqrt

RESIDUES = (173,187,283,293,307,437,523,643,677,773,787,797)
VALUES = (3,5,-7)
IDENTITY = (1,0,0,0)


def check_prime(p):
    if not 7 < p <= 1000000:
        raise ValueError("This calculator accepts integers from 8 through 1000000.")
    if any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("Composite input. The theorem requires a prime.")
    if p % 8 not in (3,5):
        raise ValueError("Outside the family. Use a prime congruent to 3 or 5 modulo 8.")


def classify(p):
    check_prime(p)
    signs = tuple(pow(d,(p-1)//2,p) for d in VALUES)
    answer = 3 if signs == (p-1,)*3 else 4
    assert answer == (3 if p % 840 in RESIDUES else 4)
    return answer, signs


def quaternion(q, p):
    inv = pow(next(x for x in q if x % p), -1, p)
    return tuple(x*inv % p for x in q)


def product_line(x,y,p):
    a,b,c,d = x
    e,f,g,h = y
    return quaternion((a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                       a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e),p)


def inverse(q):
    x,i,j,k=q
    return x,-i,-j,-k


def stabilizer(p):
    return {quaternion(q,p) for q in product((-1,0,1),repeat=4)
            if sum(x*x for x in q) in (1,2,4)}


def configuration(d,s):
    if d==3:
        return ((0,1,0,0),(0,0,1,-1),(0,0,1-s,-1-s),(1,s,0,0),(1,1,0,1+s),(1,1,1+s,0))
    if d==5:
        return ((1,-1,-1,-1),(1,-1,-1,1),(2,-1+s,-1-s,0),(1,1,-s,-1),(1,1,-1,-s),(1,1,1,s))
    if d==-7:
        return ((0,0,1,-1),(1,-1,-1,1),(2,4,-1-s,1-s),(2,2,0,1-s),(1,1,-1,-s),(2,0,1+s,0))
    raise ValueError("Unrecognized radicand")


def certificate(p,d,s):
    check_prime(p)
    if (s*s-d)%p:
        raise ValueError("Incorrect square root")
    a,b,c,t,u,v=configuration(d,s)
    H=stabilizer(p)
    assert len(H)==24
    assert all(sum(z*z for z in q)%p for q in (a,b,c,t,u,v))
    def mul(x,y):
        return product_line(x,y,p)
    src=(v,u,t,IDENTITY)
    dst=(mul(a,v),u,t,IDENTITY)
    def hit(w,i):
        return mul(inverse(dst[i]),mul(w,src[i])) in H
    masks=tuple(''.join('1' if hit(w,i) else '0' for i in range(4)) for w in (IDENTITY,a,b,c))
    assert masks==('0111','1011','1101','1110')
    remaining=H
    counts=[len(H)]
    for i in (2,1,0):
        remaining={h for h in remaining if hit(h,i)}
        counts.append(len(remaining))
    assert not remaining
    return masks,tuple(counts)


def trace(p):
    k,signs=classify(p)
    print(f"p={p}  degree={p*(p*p-1)//24}  residue={p%840}  powers={signs}  RC={k}")
    for d,sign in zip(VALUES,signs):
        if sign==1:
            s=next(a for a in range(1,p) if (a*a-d)%p==0)
            masks,counts=certificate(p,d,s)
            print(f"d={d}  s={s}  hits={' '.join(masks)}  survivors={counts}")


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('primes',type=int,nargs='*',default=[173,11,13,19,43,283])
    try:
        for p in ap.parse_args().primes:
            trace(p)
    except ValueError as exc:
        ap.error(str(exc))
