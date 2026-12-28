"""Exact checks for parity networks. Only the finite signed walks and masks are enumerated."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import os
import subprocess


def board(signs):
    """Apply the unscaled signed average by subtracting column sums from row sums."""
    horizontal=[sum(signs[3*i:3*i+3]) for i in range(3)]
    vertical=[sum(signs[j::3]) for j in range(3)]
    return [horizontal[x//3]-vertical[x%3] for x in range(9)]


def trial(bits):
    if bits not in range(512):
        raise ValueError("A board needs nine signs")
    signs=[1-2*((bits>>i)&1) for i in range(9)]
    sums=board(signs)
    return sum(v*v for v in sums),sum(map(abs,sums)),sum(a*b for a,b in zip(signs,sums))


def applied(m):
    """Tensor contraction using one row at a time."""
    if m not in range(1,5):
        raise ValueError("Use one to four boards for enumeration")
    source=[1-2*(sum(x//3 for x in word)%3==2)
            for word in product(range(9),repeat=m)]
    vec=source[:]
    for axis in range(m):
        stride=9**axis
        for start in range(0,len(vec),9*stride):
            for k in range(stride):
                ids=range(start+k,start+k+9*stride,stride)
                v=board([vec[i] for i in ids])
                for i,z in zip(ids,v):
                    vec[i]=z
    return source,vec


def differences(row):
    return tuple(int(a!=b) for a,b in zip(row,row[1:]+row[:1]))


def square():
    """Generate 48 equally likely outcomes from the colour table and binary cut labels."""
    for colours,aux in [([2,2,0,1],[0,1,0,1]),([2,0,0,1],[0,0,0,1]),
                        ([0,2,1,1],[0,0,1,1]),([0,2,1,0],[0,0,1,0])]:
        first=differences(colours)
        assert differences(aux)==(1-first[0],*first[1:])
        active=[i for i in range(4) if first[i]]
        for pair in [()]*3+list(combinations(active,2)):
            row=[0]
            for k in range(3):
                row.append(row[-1]^(k in pair))
            second=differences(row)
            assert second==tuple(int(i in pair) for i in range(4))
            last=differences([a^b for a,b in zip(aux,row)])
            for a,b in [(first,second),(second,first)]:
                yield tuple(4*x+2*y+z for x,y,z in zip(a,b,last))


def sign_errors(mask):
    signs=[(mask>>i)&1 for i in range(4)]
    return tuple(int(bit!=(i==0)) for i,bit in enumerate(differences(signs)))


def masks(m,p):
    if m<1 or m>12 or p not in range(2**m):
        raise ValueError("Enumerate at most twelve rows and use an in-range move")
    return sorted(p^e for e in range(2**m) if e.bit_count()%2==0)


def bounds(m):
    if m<2:
        raise ValueError("Width must be at least two")
    a,b=Q(3,4)**m,Q(1,4)**m
    return 4*a/(10+8*b),3*(a-b)/(2*(4+a-b)),4*a/9


def controls():
    out=[]
    for mask in range(512):
        energy,reply,same=trial(mask)
        out.append(f"board {mask} {energy} {reply} {same}")
    for m in range(1,4):
        f,g=applied(m)
        for i,(left,result) in enumerate(zip(f,g)):
            out.append(f"move {m} {i} {left} {result}")
    for j,values in enumerate(square()):
        for i,v in enumerate(values):
            out.append(f"square {j} {i} {v}")
    for mask in range(16):
        err=sign_errors(mask)
        out.append(f"fail {mask} {sum(err)}")
    for m in range(2,7):
        for p in range(2**m):
            for q in masks(m,p):
                out.append(f"mask {m} {p} {q}")
    for m in range(2,47):
        out.append(f"width {m} "+" ".join(f"{v.numerator}/{v.denominator}" for v in bounds(m)))
    return out

if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 4312
    assert trial(448)==(72,24,24)
    assert bounds(8)[2]<Q(1,20)<bounds(7)[0]
    assert sum(a*b for a,b in zip(*applied(3)))==17496
    print("4,312 exact cases for boards, words, the square and width comparisons.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"hidden-signs-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Independent Rust neighbour enumeration agrees with all 4,312 Python records.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
