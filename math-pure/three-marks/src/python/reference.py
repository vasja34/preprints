"""An independent, exact check on actual finite submodules and small ordinary charts."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import os
import subprocess


def module(slope, q):
    """Every generator here has first coordinate one."""
    if q < 1:
        raise ValueError("positive modulus required")
    return {(t, (t*slope) % q) for t in range(q)}


def window(m, p, k):
    q = p**k
    both = module(m, q) & module(0, q)
    size = len(both)
    exp = 0
    while size > 1:
        assert size % p == 0
        size //= p
        exp += 1
    return exp, k-exp


def eliminate(vectors):
    a = [list(map(Fraction, row)) for row in vectors]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        for i in range(r+1, len(a)):
            if a[i][j]:
                factor = a[i][j]/a[r][j]
                a[i] = [x-factor*y for x,y in zip(a[i], a[r])]
        r += 1
    return r


def basis(m, h, odd, label):
    e = -m if odd else -h
    u = [(1,0,h), (0,1,e), (1,1,h+e+m)][label]
    planes = [[(0,1,0),(0,0,1)],[(1,0,0),(0,0,1)],[(1,-1,0),(-m*m,0,1)]]
    return [u+(0,0,0)] + [(0,0,0)+v for v in planes[label]]


def rotate(v, n):
    first = tuple(v[i] + n*v[i+3] for i in range(3))
    return first + tuple(v[i+3] + n*first[i] for i in range(3))


def paired(a,b,n,label):
    left = basis(*a,label)
    after = [rotate(v,n) for v in basis(*b,label)]
    return eliminate(left+after)


def controls():
    rows = []
    for m in (1,2,6,24,36,72,84,128):
        for p in (2,3,5):
            for k in range(1,6):
                u,v = window(m,p,k)
                rows.append(f"window {m} {p} {k} {u} {v}")
    for m in (2,3,4,6):
        for a in (1,2,3):
            for odd in (0,1):
                b = basis(m,m**a,odd,2)
                assert gcd(*(b[0][:3])) == 1
                last = [basis(m,m**a,odd,i)[0][2] for i in range(3)]
                rows.append(f"lift {m} {a} {odd} "+" ".join(map(str,last)))
    for n in (1,2,3,6,24,36):
        for a in ((2,16,0),(3,81,1),(6,216,0),(7,343,1)):
            for b in ((2,4,1),(5,125,0),(6,1296,1)):
                for i in range(3):
                    rank = paired(a,b,n,i)
                    assert rank == 6
                    rows.append(f"pair {n} {a[0]} {b[0]} {i} {rank}")
    for k in range(1,34):
        line = sum(3-j for j,m in enumerate((2,6**4,30**16)) if m % (2**k)==0)
        plane = sum(3-j for j,m in enumerate((2,6**4,30**16)) if m*m % (2**k)==0)
        rows.append(f"clock {k} {line} {plane}")
    return rows

if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 393
    assert window(36,2,3) == (2,1)
    assert window(72,2,3) == (3,0)
    print("120 windows, 24 shears, 216 complement tests and 33 weighted clock layers checked.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"three-marks-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("All 393 independent Rust and Python rows agree.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
