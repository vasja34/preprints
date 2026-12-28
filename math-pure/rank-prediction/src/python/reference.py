"""Exact finite experiments for normalized matrix-pencil prediction."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import ceil
import os
from pathlib import Path
import subprocess


def bend(a, b, x):
    if not a <= x <= b or a == b:
        raise ValueError("A bend must lie in a positive gap.")
    return (x-a)*(b-x)/(b-a)


def greedy(R):
    """Positive reciprocal nodes, in increasing order, given as their denominators."""
    if R <= 1:
        return []
    chosen = [ceil(Q(R)/4)]
    while chosen[-1] > 1:
        n = chosen[-1]
        for m in range(1, n):
            if all(R*bend(Q(1,n), Q(1,m), Q(1,k)) <= 1 for k in range(m+1,n)):
                chosen.append(m)
                break
    return chosen


def fixed(D, degrees):
    """Price primary queries. Return both widths and which intermediate factors to omit."""
    if D <= 0 or any(d <= 0 for d in degrees):
        raise ValueError("Scale and degrees must be positive.")
    paid = sum(d*sum(greedy(Q(D,d))) for d in degrees if d < D)
    medium = sorted((i for i,d in enumerate(degrees) if D <= d < 2*D),
                    key=lambda i: -degrees[i])
    spent = 0
    skipped = []
    for i in medium:
        if spent + 2*D - degrees[i] > 2*D:
            break
        spent += 2*D - degrees[i]
        skipped.append(i)
    return paid, paid + sum(degrees[i] for i in medium[len(skipped):]), tuple(skipped)


def sparse(D, length, units):
    """An exact one-factor scan. The active mass is units/8 at the indicated length."""
    if not (D > 1 and length >= 1 and 1 <= units <= 8):
        raise ValueError("Use D>1, length>=1 and 1..8 units.")
    K = lambda j: Q(units*min(j,length),8*length)
    bought, i, j = [1], 0, 1
    while (s := (K(j)-K(i))/(j-i)) > Q(1,D):
        b = ceil(j/(2*D*s-1))
        k = j+b
        if k > D:
            break
        t = (K(k)-K(j))/b
        assert k <= 2*D*(j*(s-t) + K(k)-K(j))
        bought.append(k)
        i, j = j, k
    last = 0
    worst = Q(0)
    for end in bought:
        slope = (K(end)-K(last))/(end-last)
        for x in range(last+1,end+1):
            worst = max(worst,(K(x)-K(last)-(x-last)*slope)/x)
        last = end
    if length > last:
        worst = max(worst,(K(length)-K(last))/length)
    assert worst <= Q(1,D) and sum(bought) <= 1 + 4*D*Q(units,8)
    return bought, worst


def reading(blocks, x):
    return sum((w*min(x,u) for u,w in blocks), Q(0))


def chord(blocks, nodes):
    # This function accesses the input only at the purchased nodes.
    values = [reading(blocks,x) for x in nodes]
    secants = [(v-u)/(y-x) for x,y,u,v in zip(nodes,nodes[1:],values,values[1:])]
    return [s-t for s,t in zip(secants,secants[1:]+[0])]


def place(target, x, w):
    """Project an off-grid barycentre to adjacent legal lengths."""
    if not w or not x:
        return
    n = int(1/x)
    a,b = Q(1,n+1),Q(1,n)
    target.extend([(a,w*(b-x)/(b-a)),(b,w*(x-a)/(b-a))])


def complete(D, degrees, hidden):
    """Construct a legal discrete law, using only the purchased coordinates."""
    if sum(w for blocks in hidden for _,w in blocks)>1:
        raise ValueError("The unit mass budget is shared.")
    _, _, omitted = fixed(D,degrees)
    nodes, mass = [], []
    for i,d in enumerate(degrees):
        exponents = greedy(Q(D,d)) if d < D else ([1] if d < 2*D and i not in omitted else [])
        xs = [Q(0)] + [Q(1,j) for j in exponents]
        nodes.append(xs)
        mass.append(chord(hidden[i],xs))
    V = sum(map(sum, mass),Q(0))
    r = 1-V
    assert 0 <= V <= 1
    law = [[] for _ in degrees]
    for i,d in enumerate(degrees):
        if d >= D:
            if d < 2*D:
                weight = max(Q(0), 1-Q(d,2*D)-V) if i in omitted else mass[i][0]
                law[i].append((Q(1),weight))
            continue
        x, w = nodes[i], mass[i]
        for j, v in enumerate(w):
            h = w[j-1]/2 if j else (min(v,r/2,r*v/V) if V else Q(0))
            u = h + v/2
            if u:
                place(law[i], (x[j]*h+x[j+1]*v/2)/u, u)
        place(law[i],x[-1],w[-1]/2)
    assert all(w>=0 and (1/x).denominator==1 for blocks in law for x,w in blocks)
    assert sum(w for blocks in law for _,w in blocks)<=1
    worst = Q(0)
    for d, X, Y, xs in zip(degrees,hidden,law,nodes):
        assert all(reading(X,x)==reading(Y,x) for x in xs)
        # The difference is affine between successive knots, so these suffice.
        points = {Q(1)} | {x for x,_ in X+Y}
        worst = max(worst, max(abs(reading(X,x)-reading(Y,x))/d for x in points))
    assert worst <= Q(1,2*D)
    return law, worst


DEGREES = (1,1,3,16,16,16,32)
ATOMS = [(i,j) for i in range(3) for j in (1,4,5,16)]
ATOMS += [(i,j) for i in range(3,7) for j in (1,2)] + [(None,0)]


def three(indices):
    H=[[] for _ in DEGREES]
    for key in indices:
        i,j=ATOMS[key]
        if i is not None:
            H[i].append((Q(1,j),Q(1,3)))
    return complete(16,DEGREES,H)


def graph_rank(code):
    """Direct elimination on all four-vertex two-colour Laplacians, with t=2."""
    L=[[Q(0)]*4 for _ in range(4)]
    for a,b in combinations(range(4),2):
        code,w=divmod(code,3)
        L[a][a]+=w
        L[b][b]+=w
        L[a][b]-=w
        L[b][a]-=w
    r=0
    for j in range(4):
        k=next((k for k in range(r,4) if L[k][j]),None)
        if k is None:
            continue
        L[k], L[r] = L[r], L[k]
        for i in range(r+1,4):
            c=L[i][j]/L[r][j]
            L[i]=[x-c*y for x,y in zip(L[i],L[r])]
        r+=1
    return r


def controls():
    out=[]
    for scale in range(2,257):
        out.append(f"grid {scale} {sum(greedy(scale))}")
    for D,l,u in product((16,32,64),range(1,33),(2,5,8)):
        seq,worst=sparse(D,l,u)
        out.append(f"sparse {D} {l} {u} {sum(seq)} {worst.numerator}/{worst.denominator}")
    for t in combinations_with_replacement(range(len(ATOMS)),3):
        _,err=three(t)
        out.append(f"complete {t[0]} {t[1]} {t[2]} {err.numerator}/{err.denominator}")
    for code in range(729):
        out.append(f"graph {code} {graph_rank(code)}")
    return out

if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 3043
    assert fixed(16,[1,16,16])[:2]==(7,7)
    assert fixed(16,[1,16,16,16])[:2]==(7,23)
    assert sparse(16,5,5)==([1,2,3,4,6], Q(1,80))
    print("255 optimal lists, 288 adaptive scans, 1771 three-atom inputs and 729 graph ranks.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"rank-prediction-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("3043 exact rows agree with the independent Rust calculation.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
