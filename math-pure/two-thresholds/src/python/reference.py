"""Exact finite measurements for the two thresholds, with floating price checks."""

from collections import Counter
from fractions import Fraction as F
from math import exp, pi, sqrt
import os
from pathlib import Path
from statistics import NormalDist
import subprocess


N = 252
FIELDS = (0, 2, 3, 5, 7)


def card(w):
    """Count legal sign assignments by reading every street."""
    if not 0 <= w < 512:
        raise ValueError("A window has nine binary entries.")
    rows = [(w >> (3*j)) & 7 for j in range(3)]
    if any(row.bit_count() == 2 for row in rows) or rows[0] ^ rows[1] ^ rows[2]:
        return 0
    return 4 if w == 0 else 1


def measurements():
    sizes = Counter()
    law = [Counter() for _ in range(6)]
    for w in range(512):
        n = card(w)
        if n == 0:
            continue
        sizes[w.bit_count()] += n
        for a in range(3):
            law[a][(w >> (3*a)) & 7] += n
            c = sum(((w >> (3*i+a)) & 1) << i for i in range(3))
            law[a+3][c] += n
    return sizes, law


def rank(rows, p):
    """Integer cross multiplication, reducing after each operation if requested."""
    if p not in FIELDS:
        raise ValueError("Choose zero or a listed prime.")
    basis = {}
    for vector in rows:
        line = list(vector)
        while True:
            if p:
                line = [v % p for v in line]
            j = next((k for k, v in enumerate(line) if v), None)
            if j is None:
                break
            if j not in basis:
                basis[j] = line
                break
            v = basis[j]
            line = [v[j]*x - line[j]*y for x, y in zip(line,v,strict=True)]
    return len(basis)


def square():
    i = ((1,0),(0,1))
    x = ((0,1),(1,0))
    z = ((1,0),(0,-1))
    zx = ((0,1),(-1,0))
    def kron(a,b,sign=1):
        return [[sign*a[j//2][k//2]*b[j%2][k%2] for k in range(4)] for j in range(4)]
    return (kron(z,i),kron(i,z),kron(z,z,-1),
            kron(i,x),kron(x,i),kron(x,x,-1),
            kron(z,x),kron(x,z),kron(zx,zx))


def joint(block, index, w, p):
    rows = []
    for k in range(3):
        j = 3*index+k if index<3 else 3*k+index-3
        sign = 1-2*((w >> k) & 1)
        rows += [[v-sign*(r == c) for c,v in enumerate(a)]
                 for r,a in enumerate(block[j])]
    return 4-rank(rows,p)


def zero():
    """Rows in the half coordinates for N, T, D1, D2, D3."""
    def e(i):
        return [int(i==k) for k in range(8)]
    def f(a,b):
        return [a,b,[x+y for x,y in zip(a,b,strict=True)]]
    def add(x,y,sign=1):
        return [a+sign*b for a,b in zip(x,y,strict=True)]
    a,b,c,d = map(e,range(4,8))
    return ([e(j) for j in range(4)]+f(a,b)+f(c,d)+f(add(c,a),add(d,b))+
            f(add(c,b,-1),add(d,add(a,b))))


def seven():
    rows = []
    for slot in range(16):
        for k in range(7):
            v = [0]*56
            if 4 <= slot < 7:
                v[7*(slot-4)+k] = 1
            if slot >= 7:
                if k < 3:
                    v[21+3*(slot-7)+k] = 1
                else:
                    for j in range(2):
                        if (slot-7)%3 in (j,2):
                            v[48+4*j+k-3] = 1
            rows.append(v)
    return rows


def perpendicular(rows):
    """Produce the reflected half, solving its defining equations in unit pivots."""
    n = len(rows[0])
    pivot = [rows.index([int(k==i) for k in range(n)]) for i in range(n)]
    free = [i for i in range(len(rows)) if i not in pivot]
    dual = [[0]*len(free) for _ in rows]
    for j,f in enumerate(free):
        dual[f][j] = 1
        for k,i in enumerate(pivot):
            dual[i][j] = -rows[f][k]
    return dual


def slots(i,j):
    return {4+a for a in range(3) if a!=i} | {7+3*j+a for a in range(3) if a!=i}


def reads(rows,i,j,p):
    n = len(rows[0])
    active = slots(i,j)
    mult = len(rows)//16
    on,off = [],[]
    for s,x in enumerate(rows):
        (on if s//mult in active else off).append(x)
    return n-rank(off,p), n-rank(on,p)


def zone(r,s):
    if r < 0 or s < 0 or r+s>N:
        raise ValueError("Use the parameter triangle.")
    if max(7*r-2*s,7*s-2*r) <= 5*N:
        return 2
    return int(9*max(r,s) <= 7*N)


def tail(w,t):
    return (t+(2*w-1)*min(t,1-t))/4


def common(w,t):
    """The upper branch of the attaining rule, in exact probabilities."""
    if not F(7,9) <= w <= 1 or not 0 <= t <= 1:
        raise ValueError("Use the upper clipping interval.")
    return min(tail(w,t),F(1,4)-F(2,9)*max(0,F(3,4)-t))


def prices(r,s):
    """Decimal illustration only. The exact comparisons use integers and fractions."""
    if min(r,s)<0 or r+s>1:
        raise ValueError("Use the parameter triangle.")
    w=max(r,s)
    base = (1-r-s)/sqrt(2*pi)
    if 9*w <= 7:
        return base,0.0
    a,b=9*w-4,9*w-5
    def at(t):
        x = NormalDist().inv_cdf(t)
        return exp(-x*x/2)/sqrt(2*pi)
    return base,(2*w-1)/sqrt(2*pi)-(a*at(1.5/a)+b*at(1-1/b))/9


def controls():
    rows = [f"window {w} {card(w)}" for w in range(512)]
    block = square()
    for p in FIELDS:
        for i in range(6):
            for w in range(8):
                z = joint(block,i,w,p)
                assert z == ((4,1,1,2,2,2)[i] if p == 2 else
                             int(w.bit_count()%2 == (i < 3)))
                rows.append(f"signs {p} {i} {w} {z}")
    a = seven()
    for tag,model,expected in (("O",zero(),(0,4)),("P",a,(20,28)),("Q",perpendicular(a),(0,48))):
        for p in FIELDS:
            assert rank(model,p) == len(model)//2
            for i in range(3):
                for j in range(3):
                    x,y=reads(model,i,j,p)
                    assert (x,y)==expected
                    rows.append(f"half {tag} {p} {i} {j} {x} {y}")
    for w in range(512):
        if w.bit_count()!=5:
            continue
        h={4,5,6} | {7+k for k in range(9) if (w>>k)&1}
        for i in range(3):
            for j in range(3):
                x=len(h & slots(i,j))
                rows.append(f"mask {w} {i} {j} {x} {8-x}")
    grid = [F(i,N) for i in range(N+1)]
    for r in range(N+1):
        for s in range(N+1-r):
            rows.append(f"region {r} {s} {zone(r,s)}")
    for w in range(7*N//9,N+1):
        for t,v in enumerate(grid):
            count=36*N*N*common(grid[w],v)
            assert count.denominator==1
            rows.append(f"tail {w} {t} {int(count)}")
    return rows

if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 48573
    assert measurements()[0] == {0:4, 2:9, 6:3}
    assert zone(189,0)==1 and zone(189,32)==2
    print("Two thresholds on the axis are 2/9 for repair and 2/7 for exact measurements.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"two-thresholds-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("All 48573 measurements, classifications and tail values agree.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
