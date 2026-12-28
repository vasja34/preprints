"""Exact finite calendar certificates for offsets 0, 1, 3. No scalar path sampler."""
from fractions import Fraction as F
from itertools import product
import os
from pathlib import Path
import subprocess

P=(0,1,3)


def reports(n,alternate):
    """One input word, with star and private bits outside the first three positions."""
    if n not in range(8192):
        raise ValueError("A word has thirteen bits")
    a,b,c=[(n>>j)&1 for j in range(3)]
    left=(n>>3)&15
    right=(n>>7)&15
    last=(a^b,c) if alternate else (a,b)
    return ((b,c,left,right),(a,c,left,(n>>11)&1),(*last,right,(n>>12)&1))


def entropies(alt):
    words=[reports(n,alt) for n in range(8192)]
    out=[]
    for mask in range(8):
        seen={tuple(x[j] for j in range(3) if mask&(1<<j)) for x in words}
        bits=len(seen).bit_length()-1
        assert len(seen)==2**bits
        out.append(bits)
    return out


def correction(v):
    """Find the light indices by scanning possible heavy sets from high to low."""
    if len(v)<3 or min(v)<0:
        raise ValueError("At least three nonnegative weights are required")
    if min(v)==0:
        return F(0)
    w=sorted(v)
    for n in range(len(v),1,-1):
        h=F(sum(w[:n]),n-1)
        if w[n-1]<=h:
            assert sum(min(x,h) for x in w)==(len(v)-1)*h
            return (n-1)*h*h-sum(x*x for x in w[:n])
    raise ArithmeticError("Missing water level")


def origins(dates):
    s=set(dates)
    return sorted(i for i in s if i+1 in s and i+3 in s)


def solve(M):
    """Exact elimination for the unconstrained interior of the tested chamber."""
    n=len(M)
    a=[list(map(F,row))+[F(48)] for row in M]
    for j in range(n):
        pivot=a[j][j]
        assert pivot>0
        a[j]=[x/pivot for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]


def certificate(dates,alternate):
    """Assemble 48 times the half Hessian. Verify the active chamber and residual."""
    dates=sorted(set(dates))
    at={v:i for i,v in enumerate(dates)}
    n=len(dates)
    triples=[tuple(at[a+j] for j in P) for a in origins(dates)] if alternate else []
    gram=[[{0:48,1:10,2:2,3:10}.get(abs(i-j),0) for j in dates] for i in dates]
    heavy=[None]*len(triples)
    for _ in range(32):
        H=[row.copy() for row in gram]
        for e,skip in zip(triples,heavy):
            L=[i for i in e if i!=skip]
            for i,j in product(L,repeat=2):
                H[i][j]+=2//(len(L)-1)-2*(i==j)
        x=solve(H)
        if any(y<=0 for y in x):
            raise ArithmeticError("Outside the positive certificate class")
        new=[next((k for k in e if 2*x[k]>sum(x[j] for j in e)),None) for e in triples]
        if new==heavy:
            assert all(sum(x[j]*H[i][j] for j in range(n))==48 for i in range(n))
            energy=sum(x[i]*x[j]*gram[i][j] for i,j in product(range(n),repeat=2))/48
            extra=sum((correction([x[i] for i in e])/24 for e in triples),F())
            assert energy+extra==sum(x,F())
            return x,extra
        heavy=new
    raise ArithmeticError("No certificate found on the finite search")


def gap(dates):
    dates=set(dates)
    price=lambda b:sum(certificate(dates,b)[0],F())
    return price(False)-price(True)


def bounds(n):
    alpha,beta,k=F(1,12),F(5,24),F(3,16)
    return alpha**2*beta/(beta+k)*n/16,F(n,16)


def controls():
    rows=[]
    tables=[entropies(b) for b in [False,True]]
    assert tables[0]==tables[1]
    for i,h in enumerate(tables[0]):
        rows.append(f"bits {i} {h}")
    for a,b,c in product(range(9),repeat=3):
        loss=correction([a,b,c])
        assert F(3,2)*min(a,b,c)**2<=loss<=F(3,2)*max(a,b,c)**2
        rows.append(f"water {a} {b} {c} {int(2*loss)}")
    for mask in range(256):
        dates=[i for i in range(8) if mask & (1<<i)]
        n=len(origins(dates))
        u,v=[sum(certificate(dates,alt)[0],F()) for alt in [False,True]]
        low,high=bounds(n)
        assert low<=u-v<=high and (u>v)==bool(n)
        rows.append(f"days {mask} {n} {float(u):.7f} {float(v):.7f}")
    for r in range(3,25):
        H=(r-1)*(r*r+3)
        b=F((r-1)*(r*r+2),H)
        w=F(r,(r-1)*H)
        rows.append(f"run {r} {float(1/(1+b)):.9f} {float(1/(1+b+w)):.9f}")
    return rows


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 1015
    assert gap(P)==F(5172,144925) and gap([0,1,2])==0
    print("A complete triple changes the limiting cost by 5172/144925.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"hidden-runs-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Python and Rust agree on all 1015 rows.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
