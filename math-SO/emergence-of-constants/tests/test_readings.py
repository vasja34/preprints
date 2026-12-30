"""Checks independent of the allowance recurrence and of histogram inversion."""
import os
import subprocess
import sys
from itertools import product
from math import gcd, isqrt
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src/python"))
import reference as ref


def test_rust_and_integer_rows():
    cases, expected = [], []
    for row in ref.records("windows.csv"):
        t,u,r,a,w,w2 = map(int,row[:6])
        for radius in [r,2*r]:
            ca,cw,top,_ = ref.window(t,u,radius,False)
            assert (cw == w2 if radius != r else (ca,cw) == (a,w))
            if radius == r and row[-1] != "-":
                assert top == int(row[-1])
            cases.append((t,u,radius,0))
            expected.append((ca,cw,top,0))
    for t,u,r,k in product([0,1],range(1,11),range(1,8),range(1,6)):
        a,w,q,h = ref.window(t,u,r)
        assert ref.decode(h,r) == (a,w,isqrt(q),4*u-t*t if u<=r*r else None)
        b = ref.budget(h,k)
        assert b == ref.power_sum(h,k)
        cases.append((t,u,r,k))
        expected.append((a,w,q,b))
    raw="".join(" ".join(map(str,x))+"\n" for x in cases)
    binary=Path(os.environ["CARGO_TARGET_DIR"])/"release/emergence-of-constants-controls"
    out=subprocess.run([binary],input=raw,text=True,capture_output=True,check=True)
    assert [tuple(map(int,row.split())) for row in out.stdout.splitlines()]==expected
    assert len(cases)==1736
    assert subprocess.run([binary],input="0 0 3 1",text=True,capture_output=True).returncode


def test_explicit_words():
    for t,u,r in product([0,1],range(1,6),range(1,4)):
        prices=[]
        for x,y in product(range(-2*r,2*r+1),repeat=2):
            cost=x*x+t*x*y+u*y*y
            if cost<=r*r:
                prices.append(cost)
        h=[prices.count(j) for j in range(r*r+1)]
        for k in range(4):
            assert sum(sum(w)<=r*r for w in product(prices,repeat=k)) == ref.budget(h,k)


@pytest.mark.parametrize("h,r", [([0],1),([1,2,2,2,2],2),([1,-1],1),([1,3],1),
                                 ([1,0],1),([1,2.0],1),([1],0)])
def test_reject(h,r):
    with pytest.raises(ValueError):
        ref.decode(h,r)


def test_same_responses():
    # Generate the module spanned by v, N_a v and the four scaled routes.
    def orbit(x,y,a,b):
        m=3**b
        g=gcd(27,m*gcd(x,y))
        points={(0,0)}
        for u,v in [(x,y),(-3*a*y,x)]:
            if (u%g,v%g) not in points:
                points={((i+u*s)%g,(j+v*s)%g) for i,j in points for s in range(g)}
        return sum(1<<(27*i+j) for i,j in product(range(27),repeat=2) if (i%g,j%g) in points)
    count=0
    for x,y,expected in ref.records("images.csv"):
        for a,b in [(1,1),(1,2),(2,2),(1,3),(2,3)]:
            assert orbit(int(x),int(y),a,b)==int(expected,16)
            count+=1
    assert count==3645


def test_square_magnitudes():
    for a,b in product([1,2],[1,2,3]):
        m=3**b
        possible={(3*a*z*z-m*q*z)%(m*m) for q in range(m) for z in range(m*m)}
        for n in range(1,28):
            assert (n*n%(m*m) in possible)==(n%m==0)
            if n%m==0:
                assert (-n+3*a*n)%m==0


def test_bracket_and_commands():
    for k in range(1,8):
        assert ref.bracket(5,5**k,k,100)==100*k
    for data,result in [("1,2,2,4,2","B=53"),("1,2,0,2,6","B=33")]:
        out=subprocess.check_output([sys.executable,"-IB","src/python/reference.py","2","2",data],
                                    cwd=ROOT,text=True)
        assert result in out



def test_axis_drift(monkeypatch):
    # A one-list discrepancy can leave every printed decimal unchanged.
    correct = ref.power_sum
    def altered(prices, exponent):
        return correct(prices, exponent) + 1
    monkeypatch.setattr(ref, "power_sum", altered)
    with pytest.raises(ArithmeticError, match="Axis count or endpoint mismatch at R=22"):
        ref.opening()
