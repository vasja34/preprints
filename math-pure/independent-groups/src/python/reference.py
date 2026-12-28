"""Finite events and angular prices. The direct integral uses a separate axis."""
from itertools import combinations, product
from collections import Counter
from math import asin, erfc, exp, fsum, log, pi, sqrt, tan
import os
from pathlib import Path
from statistics import NormalDist
import subprocess


def columns(kind):
    if kind not in (4, 7):
        raise ValueError("Use the four-column or seven-column array")
    return (1, 2, 4, 7) if kind == 4 else tuple(range(1, 8))


def words(kind):
    return [tuple(sum(a*b for a, b in zip(bits, digits(d))) % 2
                  for d in columns(kind)) for bits in map(digits, range(8))]


def digits(n):
    return tuple(map(int, format(n, "03b")[::-1]))


def event(kind, mask):
    if not 0 < mask <= 255:
        raise ValueError("Choose a nonempty subset of the eight rows")
    selected = [row for i, row in enumerate(words(kind)) if mask & (1 << i)]
    s = len(selected)
    counts = [sum(column) for column in zip(*selected)]
    energy = sum((s-2*k)**2 for k in counts)
    divergence = fsum(t/s*log(2*t/s) for k in counts for t in (k,s-k) if t)
    return s, counts, energy, divergence


def controls():
    records = []
    for kind, strength in ((4,3),(7,2)):
        for cols in combinations(range(kind),strength):
            c = Counter(tuple(row[j] for j in cols) for row in words(kind))
            assert len(c)==2**strength
            for value in product(range(2), repeat=strength):
                n = c[value]
                assert n == 8//(2**strength)
                records.append(f"T{kind} {''.join(map(str,cols))} {''.join(map(str,value))} {n}")
        for mask in range(1,256):
            s, counts, energy, value = event(kind,mask)
            assert energy <= s*(8-s)
            if kind==7:
                assert energy == s*(8-s)
            assert value <= kind*log(8/s)/3 + 2e-14
            records.append(f"E{kind} {mask} {s} {','.join(map(str,counts))} {energy}")
    return records


def q(x):
    return erfc(x/sqrt(2))/2


def phi(x):
    return exp(-x*x/2)/sqrt(2*pi)


def simpson(f,a,b,panels):
    if panels <= 0 or panels%2:
        raise ValueError("Use a positive even panel count")
    h=(b-a)/panels
    return h/3*fsum((1 if i in (0,panels) else 4 if i%2 else 2)*f(a+h*i)
                    for i in range(panels+1))


def prices(n,r):
    if n < 2 or not 0 <= r <= 1:
        raise ValueError("Use n at least two and correlation between zero and one")
    t=-NormalDist().inv_cdf(1/n)
    d=sqrt((1-r)*(1+r))
    s=t*r/(1+d)
    direct=q(s) if r==1 else q(s)+n*simpson(lambda x:phi(x)*q((r*x-s)/d),t,t+12,32768)
    y=asin(r)
    def f(u):
        return phi(t*tan(u/2))
    forward=1-n*phi(t)*simpson(f,0,y,8192)
    reverse=1/n+n*phi(t)*simpson(f,y,pi/2,8192)
    return direct,forward,reverse


def price_grid():
    for n in (2,4,1000,6000,10**6,10**9):
        for r in (0,.125,.5,1/sqrt(3),1/sqrt(2),.9,.99,.999,1):
            direct,left,right=prices(n,r)
            yield max(abs(direct-left),abs(direct-right))


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 626
    errors=list(price_grid())
    assert len(errors)==54 and max(errors)<1e-10
    print("Checked 510 events, 116 projected cells and 54 numerical prices.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"independent-groups-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("All 626 independent Rust and Python rows agree.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
