"""Calculations for the two late lags. The displayed probabilities are exact-law predictions."""
from collections import deque
from itertools import product
from math import atan, erfc, exp, floor, pi, sqrt
import os
from pathlib import Path
import subprocess


def paths(n):
    """Build the admissible heights recursively, pruning debts and impossible ends."""
    def step(word):
        left = n+1-len(word)
        if left == 0:
            yield word
        else:
            for x in range(max(0,word[-1]-1),min(left-1,word[-1]+1)+1):
                yield from step(word + (x,))
    yield from step((0,))


def match(walk):
    """One unit belongs to a prefix if exactly its first endpoint has entered."""
    pending = deque()
    edges = []
    if not walk or walk[0] or walk[-1]:
        raise ValueError("An endpoint is not zero")
    for j, (u,v) in enumerate(zip(walk,walk[1:]),1):
        if v < 0 or abs(v-u)>1:
            raise ValueError("Illegal height at cell "+str(j))
        if v > u:
            pending.append(j)
        if v < u:
            edges.append((pending.popleft(),j))
    assert not pending
    assert list(walk) == [sum(a<=j<b for a,b in edges) for j in range(len(walk))]
    return edges


def arch(n,phase):
    if not 0 <= phase < 1 or n < 1:
        raise ValueError("positive size and phase in [0,1) required")
    return [floor(j*(n-j)/n+phase) for j in range(n+1)]


def normal_tail(x):
    return erfc(x/sqrt(2))/2


def band(t,h,n=4096,u=1.):
    if h < 0 or not 0 < t < u or n < 1:
        raise ValueError("Need a nonnegative width, 0 < t < u and a positive panel count")
    scales = [sqrt(2),sqrt(t),sqrt(u)]
    p = [atan(x/sqrt(2))/pi for x in scales]
    q = atan(sqrt((u-t)/(2+t)))/pi
    pairs = [p[0]+p[1],p[0]+p[2],q]
    charge = [0.] + p
    for j in range(n):
        x = h*(j+.5)/n
        prob = (h/n)*exp(-x*x/4)/sqrt(pi)
        charge[0] += prob
        for i,d in enumerate(scales,1):
            charge[i] -= prob*normal_tail(x/d)
    gap = sum(pairs)/2-sum(charge)
    raw = sqrt(2/pi)*(sqrt(2)+(sqrt(t)+sqrt(u)+sqrt(u-t))/2)
    due = 2*h+sum(2*(d*exp(-.5*(h/d)**2)/sqrt(2*pi)-h*normal_tail(h/d)) for d in scales)
    return gap,raw-due,pairs,charge


def best(t,u=1.):
    if not 0 < t < u:
        raise ValueError("The two lags must be in increasing positive order")
    a,b = 0., 4*(sqrt(2)+sqrt(u))
    for _ in range(64):
        m = (a+b)/2
        if sum(normal_tail(m/d) for d in (sqrt(2),sqrt(t),sqrt(u)))>1:
            a=m
        else:
            b=m
    return (a+b)/2


def F(x,n=8192):
    """Composite Simpson quadrature in the original variable."""
    if x<0 or n<2 or n%2:
        raise ValueError("Use a nonnegative frequency and an even panel count")
    return (1+exp(-x)+sum((4 if i%2 else 2)*exp(x*((i/n)**2-1)) for i in range(1,n)))/(3*n)


def forecast(r,x):
    if r<=0:
        raise ValueError("Use a positive ratio")
    return sqrt(r)*F(r*x)/F(x)


def peak(r):
    if not 0<r<1:
        raise ValueError("An interior peak requires a backward prediction")
    L = lambda x:x+.5-.5/F(x)
    a,b = 1.,8.
    while L(b)>L(r*b):
        b*=2
        if b>128:
            raise ValueError("Peak outside this finite search")
    for _ in range(36):
        m=(a+b)/2
        if L(m)>L(m*r):
            a=m
        else:
            b=m
    return a,forecast(r,a)


def controls():
    rows=[]
    for n in (8,10):
        for w in paths(n):
            edges=match(w)
            rows.append("".join(map(str,w))+" "+" ".join(f"{i}-{j}" for i,j in edges))
    assert len(rows)==2511
    for x,t,u,s,b in product(range(2),repeat=5):
        demand=((x!=t)+(x!=u)+(t!=u))//2
        credit=1 if b else (x!=s)+(t!=s)+(u!=s)
        assert demand<=credit
        rows.append(f"row {demand} {credit}")
    for t in (1/64,1/25,1/8,1/4):
        for j in (0,4,8,14,16,20,24,32):
            gap,cost,_,_=band(t,j/100)
            rows.append(f"band {j} {gap:.8f} {cost:.8f}")
        rows.append(f"best {best(t):.8f}")
    for r in (.25,.5,1.,2.,4.):
        for x in (0.,.5,1.,4.,8.,10.44,16.):
            rows.append(f"gain {forecast(r,x):.7f}")
    return rows


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 2614
    g,c,_,_ = band(1/64,.16)
    assert g>0.0049 and c>0.0174
    print("At four times the sign gap exceeds 0.0049 and the range gap exceeds 0.0174.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"brownian-neighbours-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Python and Rust agree on all 2614 rows.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
