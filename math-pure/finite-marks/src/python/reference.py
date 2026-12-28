"""Finite checks for the meter, bands, surviving charges and seed assignments."""
import os
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import subprocess


def meter(word):
    """Each digit is twice the physical brightness. Sum the geometric tail."""
    if any(x not in (0,1,2) for x in word):
        raise ValueError("brightness")
    n = len(word)
    base = sum((Q(x, 2**(i+2)) for i,x in enumerate(word)), Q(0))
    first = base + Q(1, 2**(n+1))
    second = base + Q(1, 2**(n+2)) / (1-Q(1,2))
    assert first == second and first <= 1
    return first


def hat(n, z):
    """Evaluate at z = -log2(s) on an exact rational grid."""
    if n<1 or z<0:
        raise ValueError("hat domain")
    entries = []
    for j in range(int(z)+2):
        height = max(Q(0), 1-abs(z-j))
        if not height:
            continue
        scale = 2**(n+j+3)
        entries.append((j,height,height/scale,scale**2))
    assert len(entries) <= 2 and sum(row[1] for row in entries)==1
    assert max(row[1] for row in entries) >= Q(1,2)
    return entries


def transmitted(t,k,later,rank=Q(1,2)):
    if not 0 <= t <= 1 or k < 1 or not 0 <= rank <= 1:
        raise ValueError("signal")
    if min(later,default=0) < 0 or sum(later)>Q(1,4):
        raise ValueError("overwrite budget")
    raw = k*t*rank
    remains = raw
    for x in later:
        remains *= 1-x
    assert raw*Q(3,4) <= remains
    return raw, remains, raw*Q(3,4)


def columns(stops):
    """Six levels, the first three named primes and the fresh prime per level."""
    if len(stops)!=4 or any(not 0<=n<=6 for n in stops):
        raise ValueError("stopping levels")
    events=[]
    for n in range(1,7):
        if stops[0] and n>=stops[0]:
            break
        events.append((n+1,n))
        for i in range(1,min(3,n)+1):
            if not stops[i] or stops[i]>n:
                events.append((i,n))
    return [sum(p==j for p,n in events) for j in range(1,8)]


def partition(weights):
    """Exact minimax cost for atoms specified in twelfths."""
    if any(w<0 for w in weights) or sum(weights)>12:
        raise ValueError("seed budget")
    loads = []
    for bits in product((False,True),repeat=len(weights)):
        a,b = (sum(w for v,w in zip(bits,weights) if v==flag) for flag in (False,True))
        loads.append(max(a,b))
    return Q(min(loads),12)


def patch(v):
    """Taper totals by parity and an active centre on a compact range."""
    if abs(v)>6:
        raise ValueError("band range")
    active=[]
    count=[Q(0),Q(0)]
    for z in range(-7,8):
        t = max(0,min(1,3-3*abs(v-z)))
        count[z%2] += t
        if abs(v-z)<Q(2,3):
            active.append(z)
    assert active and all(count[z%2]==1 for z in active)
    assert max(count)<=1
    return count


def wait_cost(alpha,m):
    """Sum finite success branches and their complementary mass."""
    if m<0 or not 0<alpha<=1:
        raise ValueError("trial parameters")
    prob=Q(1)
    paid=Q(0)
    for _ in range(m):
        paid+=prob
        prob-=alpha*prob
    expected=paid+prob/alpha
    return prob,expected


def controls():
    rows=[]
    for n in range(5):
        for code,word in enumerate(product(range(3), repeat=n)):
            rows.append(f"meter {n} {code} {meter(word)}")
    for n in range(1,9):
        for tick in range(49):
            items=hat(n,Q(tick,8))
            j,h,t,k=max(items,key=lambda row: row[1])
            raw,left,lower=transmitted(t,k,[Q(1,8),Q(1,16),Q(1,16)])
            rows.append(f"hat {n} {tick} {j} {t} {k} {raw} {left} {lower}")
    for code,word in enumerate(product(range(7),repeat=4)):
        rows.append("local "+str(code)+" "+" ".join(map(str,columns(word))))
        if sum(word)<=12:
            rows.append(f"risk {code} {partition(word)}")
    for z in range(-72,73):
        a,b=patch(Q(z,12))
        rows.append(f"bands {z} {a} {b}")
    for a in range(1,9):
        for m in range(13):
            miss,bill=wait_cost(Q(a,8),m)
            rows.append(f"restart {a} {m} {miss} {bill}")
    for i in range(1,17):
        for m in [*range(1,17),32,64]:
            tail = sum((Q(1,2**r) for r in range(i+1,19)),Q(1,2**18))
            rows.append(f"gain {i} {m} {min(1,tail*m)}")
    return rows

if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 4767
    assert meter([2,0,1]) == Q(5,8)
    assert wait_cost(Q(3,4),3) == (Q(1,64),Q(4,3))
    print("121 meters, 392 hats, 2401 prime lists, 1316 seed partitions, 145 bands, 104 trials and 288 gains.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"finite-marks-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("4767 exact rows agree with the independent Rust calculation.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
