#!/usr/bin/env python3
"""Reproduce the prime-independent finite checks by integer arithmetic.
The Lean proofs make no calls to this file. The line labels here are independent.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd
from functools import lru_cache
from json import dumps


def line(v):
    c = gcd(*v)
    if next(t for t in v if t) < 0:
        c = -c
    return tuple(t//c for t in v)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mul(x,y):
    a,b,c,d = x
    u,v,w,z = y
    return line((a*u-b*v-c*w-d*z,a*v+b*u+c*z-d*w,
                 a*w-b*z+c*u+d*v,a*z+b*w-c*v+d*u))


def inv(x):
    a,b,c,d = x
    return line((a,-b,-c,-d))


def cross(x,y):
    a,b,c = x
    d,e,f = y
    return (b*f-c*e,c*d-a*f,a*e-b*d)


def norm(v):
    return dot(v,v)


def standard(v):
    return v if norm(v) == 4 else tuple(2*a for a in v)


def unit(n):
    return n != 0 and 210**24 % n == 0


def maybe(u,v):
    return not unit(u-v)


def minor(a,b,c,i,j,k):
    return 8*(a*b*c + 2*i*j*k - a*k*k - b*j*j - c*i*i)


def permitted(a,b,c,i,j,k):
    d = minor(a,b,c,i,j,k)
    return {q for q in (2,4,6,8) if maybe(d,q*a*b*c) and not (q == 6 and a == b == c)}


def options(m,n):
    d = 2 if m == n == 4 else 4
    return 0,d,-d


def check(a,b,c,t,u,v):
    A,B = a[1:],b[1:]
    h,j = 2*u-a[0]*t, 2*v-b[0]*t
    m = cross(A,B)
    e = norm(m)
    z = norm(B)*h - dot(A,B)*j
    w = norm(A)*j - dot(A,B)*h
    D = (4*c-t*t)*e - z*h - w*j
    if D in {-448,512,80,768,2048}:
        return D
    assert D in {0,64,256,576,1024} and unit(2*e)
    s = {0:0, 64:8, 256:16, 576:24, 1024:32}[D]
    for sign in (-1,1):
        r = (e*t, *(z*x + w*y + sign*s*n for x,y,n in zip(A,B,m)))
        assert all(t in {0,2*e,-2*e,4*e,-4*e} for t in r)
    return D


def main():
    one = (1,0,0,0)
    unit_i,unit_j = (0,1,0,0),(0,0,1,0)
    H = {line(v) for v in product((-1,0,1),repeat=4) if norm(v) in (1,2,4)}
    assert len(H) == 24
    assert all(mul(x,y) in H for x,y in product(H,repeat=2))
    for w,n in product(product((-2,-1,0,1,2),repeat=4),(4,8)):
        if maybe(norm(w),n):
            assert line(w) in H
    @lru_cache(None)
    def words(x,y,d):
        if d == 0:
            return {one}
        W = words(x,y,d-1)
        return W | {mul(a,b) for a,b in product((x,y),W)}
    admissible = set()
    counts = Counter()
    pairs = 0
    for x,y in permutations(H-{one},2):
        if mul(x,x) == y or mul(y,y) == x or mul(x,y) == one:
            continue
        pairs += 1
        if not {unit_i,unit_j} <= words(x,y,6):
            admissible.add((x,y))
        a,b = standard(x),standard(y)
        m,n = norm(a),norm(b)
        i,j,k = 2*a[0],2*b[0],dot(a,b)
        z = minor(4,m,n,i,j,k)
        assert z in {4*m*n*w for w in (2,4,6,8)} and not (z == 24*m*n and m == n == 4)
        for c in (4,8):
            for t,u,v in product(options(4,c), options(m,c), options(n,c)):
                F = permitted(4,m,c,i,t,u), permitted(4,n,c,j,t,v), permitted(m,n,c,k,u,v)
                if not all(F):
                    continue
                if z == 24*m*n and not all(6 in w for w in F):
                    continue
                counts[check(a,b,c,t,u,v)] += 1
    survivors = 0
    for x,y in admissible:
        for z in H:
            if {(x,z),(y,z),(mul(inv(x),y),mul(inv(x),z))} <= admissible:
                survivors += 1
                assert z in words(x,y,2)
    print(dumps(dict(pairs=pairs, tested=54*pairs, retained=sum(counts.values()),
                     discriminants=counts, allowed_pairs=len(admissible),
                     final_word_checks=survivors),sort_keys=True))


if __name__ == "__main__":
    main()
