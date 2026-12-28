"""The primal approach. Construct V as a quotient and test all its subspaces."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import os
from pathlib import Path
import subprocess

# Two bits a,b encode a+b*alpha with alpha^2=1+alpha.
MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))


def echelon(rows):
    """Reduce the three diagonal relations in the eight formal generators."""
    data = [list(r) for r in rows]
    pivots = []
    for j in range(len(rows[0])):
        r = len(pivots)
        k = next((i for i in range(r,len(data)) if data[i][j]),None)
        if k is None:
            continue
        data[k],data[r] = data[r],data[k]
        factor = MUL[data[r][j]].index(1)
        data[r] = [MUL[factor][v] for v in data[r]]
        for i,old in enumerate(data):
            if i!=r and old[j]:
                data[i] = [x ^ MUL[old[j]][y] for x,y in zip(old,data[r])]
        pivots.append(j)
    return pivots,data[:len(pivots)]


def fourth(key):
    if type(key) is not int or key not in range(18):
        raise ValueError("choose one of the eighteen available fourth lines")
    return (1,key+2,0) if key<2 else ((key-2)//4,(key-2)%4,1)


def image_columns(key):
    """Choose coordinates on each local quotient independently, then pass to V."""
    lines = [(1,0,0),(0,1,0),(1,1,0),fourth(key)]
    relations = [[],[],[]]
    for line in lines:
        pivot = next(i for i,x in enumerate(line) if x)
        inv = MUL[line[pivot]].index(1)
        for j in range(3):
            for k in range(3):
                if k!=pivot:
                    entry = int(j==k)
                    if j==pivot:
                        entry ^= MUL[inv][line[k]]
                    relations[j].append(entry)
    pivots,rows = echelon(relations)
    free = [j for j in range(8) if j not in pivots]
    assert len(free) == 5
    columns = []
    for j in range(8):
        if j in pivots:
            residual = rows[pivots.index(j)]
            columns.append(tuple(residual[k] for k in free))
        else:
            columns.append(tuple(int(j==k) for k in free))
    return columns


def mask(basis):
    """Represent a subspace by its set of nonzero five-symbol vectors."""
    span = [0]
    for v in basis:
        images = [sum(MUL[c][x] << (2*j) for j,x in enumerate(v)) for c in range(4)]
        span = [s ^ t for s in span for t in images]
    return sum(1 << z for z in set(span) if z)


def subspaces():
    for u in range(6):
        for pivots in combinations(range(5),u):
            free = [(i,j) for i,k in enumerate(pivots)
                    for j in range(k+1,5) if j not in pivots]
            rows = [[int(j==k) for j in range(5)] for k in pivots]
            for entries in product(range(4),repeat=len(free)):
                for (i,j),x in zip(free,entries):
                    rows[i][j] = x
                yield u,mask(rows)


def histogram(key,spaces):
    cols = image_columns(key)
    for k in range(1,5):
        for indices in combinations(range(4),k):
            selected = [v for j in indices for v in cols[2*j:2*j+2]]
            assert len(echelon(selected)[0])==min(2*k,5)
    planes = [mask(cols[2*i:2*i+2]) for i in range(4)]
    dim = {0:0,3:1,15:2}
    h = Counter((u,*(dim[(v & plane).bit_count()] for plane in planes))
                for u,v in spaces)
    assert h.total()==12278
    if key<2:
        assert (2,1,1,1,1) in h
        # Common denominator 12. First two heights 1/2, final three 1/3.
        for u,*m in h:
            assert 3*sum(m)<=6*min(u,2)+4*max(0,u-2)
    else:
        assert (3,1,1,1,2) in h
        assert (2,1,1,1,1) not in h
        for u,*m in h:
            assert sum(m)+m[2]<=2*u
    return h


def bounds(d,D):
    """N=4. Use b_j=2+2/j and the affine interpolant of the reciprocal."""
    if type(d) is not int or type(D) is not int or d<1 or not 2*d<=D<=3*d:
        raise ValueError("positive integer dimensions with 2d <= D <= 3d required")
    beta = F(D,d)
    if D==2*d:
        lower = F(1,2)
    else:
        j = 2*d//(D-2*d)
        h,l = 2+F(2,j),2+F(2,j+1)
        assert l<=beta<=h
        lower = (h+l-beta)/(h*l)
    upper = (5-beta)/6
    graph = (16*lower-4)/beta
    assert 1/beta<=lower<=upper
    return lower,upper,graph


def controls():
    all_u = list(subspaces())
    assert len(all_u)==len(set(all_u))==12278
    rows = []
    for key in range(18):
        h = histogram(key,all_u)
        for signature,freq in sorted(h.items()):
            rows.append("cell "+" ".join(map(str,(key,*signature,freq))))
    for d in range(1,26):
        for D in range(2*d,3*d+1):
            out = [i for f in bounds(d,D) for i in (f.numerator,f.denominator)]
            rows.append("range "+" ".join(map(str,(d,D,*out))))
    return rows


if __name__ == "__main__":
    rows = controls()
    assert bounds(5,13)==(F(77,200),F(2,5),F(54,65))
    print("Checked 221004 subspaces with multiplicities and 350 exact four-observer ranges.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"local-prices-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("The dual projection counts and integer recursions agree with the primal calculation.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
