"""Exact finite controls. No call here estimates a rank or a pairing."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
import os
from pathlib import Path
import subprocess


def partitions(n, word="0"):
    """All equivalence relations in restricted growth order."""
    if len(word) == n:
        yield word
        return
    for label in range(int(max(word)) + 2):
        yield from partitions(n, word + str(label))


def refines(fine, coarse):
    return len(set(zip(fine, coarse))) == len(set(fine))


def independent(x, y, condition=None):
    groups = defaultdict(list)
    if condition is None:
        condition = [None] * len(x)
    for a,b,c in zip(x,y,condition,strict=True):
        groups[c].append((a,b))
    for rows in groups.values():
        pairs = Counter(rows)
        left = Counter(a for a,_ in rows)
        right = Counter(b for _,b in rows)
        if any(pairs[a,b]*len(rows) != na*nb for a,na in left.items()
               for b,nb in right.items()):
            return False
    return True


def entropy(x):
    """2^(n H(x)), exactly, for n equiprobable observations."""
    n = len(x)
    return F(n**n, prod(c**c for c in Counter(x).values()))


def mutual(a,b):
    return entropy(a)*entropy(b)/entropy(list(zip(a,b,strict=True)))


def controls():
    s,u,v = map(list,zip(*product(range(2),repeat=3)))
    a = list(zip(u,v))
    parity = [i^j for i,j in a]
    d = [p if b else None for b,p in zip(s,parity)]
    y = [pair if b else None for b,pair in zip(s,a)]
    ju,jv = list(zip(u,d)),list(zip(v,d))
    assert independent(u,v) and independent(u,d) and independent(v,d)
    assert independent(ju,jv,y) and not independent(ju,jv)
    assert entropy(d)==2**12 and mutual(d,parity)==mutual(d,a)==2**4
    assert entropy(y)==2**16 and mutual(a,y)==2**8
    assert refines(y,d) and len(set(zip(ju,jv)))==8
    assert independent(parity,u) and independent(parity,v)
    assert independent(s,a)
    out = []
    violations = []
    comparable = []
    count = 0
    for j in partitions(8):
        count += 1
        images = ([j[i^1] for i in range(8)], [j[i^2] for i in range(8)],
                  [j[4*b+2*z+w] for b,w,z in zip(s,u,v)])
        if not all(refines(j,image) for image in images):
            continue
        out.append(j)
        if mutual(j,u)**3 > entropy(j):
            violations.append(j)
        if refines(j,a) or refines(a,j):
            comparable.append(j)
    assert count==4140 and len(out)==14 and violations==["01230123"]
    assert comparable==["00000000","01100110","01230123","01234567"]
    good = []
    for i in range(16):
        rule = f"{i:04b}"
        msg = [rule[2*p+q] if b else None for b,p,q in zip(s,u,v)]
        if independent(msg,u) and independent(msg,v):
            good.append(rule)
    assert good==["0000","0110","1001","1111"]
    out += ["rule "+row for row in good]
    for m in range(2,13):
        data = [(b,t,r,word,b*int(word!=0)) for b,t,r in product(range(2),repeat=3)
                for word in range(2**m)]
        cells = Counter((b,g) for b,_,_,_,g in data)
        out.append(f"counts {m} " + " ".join(str(cells[x]) for x in product(range(2),repeat=2)))
        if m==7:
            erasure(data)
    return out


def erasure(data):
    s,u,v,b,t = map(list,zip(*data))
    n = len(s)
    assert n==1024 and sum(t)==508
    a = list(zip(u,v))
    x = list(zip(u,v,s))
    r = [p^q for p,q in a]
    d = [p if z else None for p,z in zip(r,s)]
    c = [p if z else None for p,z in zip(r,t)]
    w,y = list(zip(d,b)),list(zip(a,t))
    assert independent(w,x,d) and independent(a,t)
    assert len(set(zip(w,y)))==n and len(set(zip(w,x)))==n
    assert refines(w,c) and refines(y,c)
    assert entropy(y)/entropy(c) == 2**(n*3//2+4)
    assert mutual(w,y)==entropy(y)/2**(n*3//2)
    assert entropy(list(zip(s,t)))/entropy(t) >= 2**(n*7//256)


def margins():
    h, k, xmin = F(3,2), F(21,50), F(18,25)
    assert (xmin+F(1,2))**2 < h < (h*F(5,6))**2
    high = 2*k-1 + xmin*k*(1-k)/(h-k)
    def low(m):
        return xmin/h*((h-k-1)*F(m,2)-F(1,4))/2**m
    assert high == F(3,1250) and low(7)==F(9,80000) and low(6)<0
    step = F(1,100000)
    assert 2*step*min(high,low(7))-8*step**2 > F(1,10**9)
    assert F(1,30720**2 * 10**18)>F(1,10**27)
    assert F(13,5)**2/F(23,8)>F(7,3)
    for e,f in product([F(-1,8),F(1,8)],repeat=2):
        assert 2*(F(1,4)+e) < 1+f < 2*(F(3,4)+e)


if __name__ == "__main__":
    expected = controls()
    margins()
    print("4140 partitions, 14 invariant, one entropy exception. Both margins and the delay bound pass.")
    if target:=os.environ.get("CARGO_TARGET_DIR"):
        exe = Path(target)/"release"/"path-factorization-controls"
        actual = subprocess.check_output([exe],text=True).splitlines()
        assert expected==actual, (expected,actual)
        print("Python and Rust agree on the full invariant list, 16 rules and 11 erasure tables.")
    else:
        print("Python only. Run the verification script for the Rust comparison.")
