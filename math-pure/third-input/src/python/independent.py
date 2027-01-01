"""Check the calculation modulo four by dual spaces and direct restrictions.

Here all binary masks use row-major bits with the first entry least significant.
Dot products in the dual use transposed trace coordinates, so rank is unchanged.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

I = 273
FORMS = dict(scalar=(), N=(2,), row=(2, 4), col=(32, 4),
             Jordan=(34, 4), all=(2, 4, 32))
V = range(512)


def span(b):
    out = [0]
    for a in b:
        out += [a ^ v for v in out]
    return out


def spaces(basis, k):
    # Split by intersection with the last coordinate hyperplane.
    if k == 0:
        yield (), basis
    elif k <= len(basis):
        for b, c in spaces(basis[:-1], k):
            yield b, (*c, basis[-1])
        for b, c in spaces(basis[:-1], k - 1):
            for u in span(c):
                yield (*b, u ^ basis[-1]), c


def vec(a):
    return tuple((a >> j) & 1 for j in range(9))


def bits(a):
    return sum((x & 1) << j for j, x in enumerate(a))


def det(x):
    a,b,c,d,e,f,g,h,i = vec(x)
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def outer(v, w):
    return bits((v >> i & 1)*(w >> j & 1) for i in range(3) for j in range(3))


def scalar():
    # For a scalar residue, test dimension-four and dimension-two normal
    # spaces in the traceless hyperplane. A signature is the COMPLETE set
    # of singular normals, which determines and is determined by its span.
    singular = [not (det(v) % 2) for v in V]
    tr0 = (2,4,8,32,64,128,17,257)
    planes = {frozenset((i,j,i^j)) for i,j in combinations(range(1,8),2)}
    accepts = []
    for p,q in product(planes,repeat=2):
        rows = [outer(i,j) for i in p for j in q]
        accepts.append({n for n in V if all((n & z).bit_count()%2==0 for z in rows)})
    assert len(accepts)==49
    # e=10 forces B full. Each order-16 subgroup has nonzero residue.
    # Their outer product would give rank one in the scalar residue.
    seen=set()
    counts=[]
    for dim in (4,2):
        tested=kept=defects=0
        for b,_ in spaces(tr0,dim):
            tested+=1
            if dim==2 and not any(all(n in ok for n in b) for ok in accepts):
                continue
            kept+=1
            sig=tuple(sorted(x for x in span(b) if singular[x]))
            if len(sig)<1<<dim:
                basis={0}
                for x in sig:
                    if x not in basis:
                        basis.update([y^x for y in basis])
                if len(basis)<1<<dim:
                    assert dim==4 and len(basis)==8
                    defects+=1
            if sig in seen:
                raise ValueError("collision in scalar residue")
            seen.add(sig)
        counts.append((tested,kept,defects))
    assert counts==[(200787,200787,168),(10795,1463,0)]
    print('scalar via all singular normals',counts,'plus one rejected full layer')


def mult(x,y):
    return tuple(sum(x[3*i+r]*y[3*r+j] for r in range(3)) %4
                 for i in range(3) for j in range(3))


def select(B):
    left=set(V)
    cosets=[]
    while left:
        k=min(left)
        left.difference_update(v^k for v in B)
        cosets.append(k)
    return cosets


def halves(r):
    return bits(r),bits(v//2 for v in r)


@lru_cache(None)
def products(e):
    # Generate subgroups as kernels (perpendicular spaces) in (Z/4)^3.
    points=list(product(range(4),repeat=3))
    if e==8:
        normals=[a for a in points if max(a)<2 and any(a)]
        planes=[tuple(b for b in normals if not(sum(x*y for x,y in zip(a,b))%2))
                for a in normals]
        return [tuple((0,bits(x*y for x in v for y in w)) for v in p for w in q)
                for p,q in product(planes,repeat=2)]
    assert e==10
    def sub(a,b):
        return frozenset(tuple((i*x+j*y)%4 for x,y in zip(a,b)) for i,j in product(range(4),repeat=2))
    tiny={sub(a,b) for a,b in combinations(points,2)}
    groups=[]
    for t in tiny:
        if len(t)==4:
            groups.append([a for a in points if all(sum(x*y for x,y in zip(a,b))%4==0 for b in t)])
    assert len(groups)==35 and all(len(g)==16 for g in groups)
    return [tuple(set(halves(tuple(x*y for x in v for y in w)) for v in p for w in q))
            for p,q in product(groups,repeat=2)]


def domains():
    # Distinct kernels, deduplicated by their points rather than by scaling.
    points=list(product(range(4),repeat=3))
    sets={}
    for row in points:
        if not any(x%2 for x in row):
            continue
        p=tuple(v for v in points if sum(x*y for x,y in zip(row,v))%4==0)
        sets[p]=next((v,w) for v,w in combinations(p,2)
                     if bits(v) and bits(w) and bits(v)!=bits(w))
    assert len(sets)==28
    return tuple(sets.values())


@lru_cache(None)
def restriction(x,y,k):
    a,b=vec(x),vec(y)
    return tuple(sum((a[i+j]+2*b[i+j])*v[j] for j in range(3))%4
                 for v in PLANES[k] for i in (0,3,6))


PLANES=domains()


def nonscalar():
    total=Counter()
    for label,rad in list(FORMS.items())[1:]:
        s=span((I,)+rad)
        complement=[]
        generated=set(s)
        for i in range(9):
            if 1<<i not in generated:
                complement.append(1<<i)
                generated.update([a^(1<<i) for a in generated])
        size=len(rad)+1
        # All retained nonscalar rings are closed. It suffices to exclude
        # one even element per nonzero coset using an actual input pair.
        for e in (6,8,10,12):
            dim=e-2*size
            if not 0<=dim<=len(complement):continue
            pool=[] if e in (6,12) else [t for t in products(e) if all(x in s for x,_ in t)]
            for extra,_ in spaces(tuple(complement),dim):
                B=set(span((I,)+rad+extra))
                if any(bits(mult(vec(x),vec(y))) not in B
                       for r,z in product(rad,extra) for x,y in ((r,z),(z,r))):
                    continue
                reps=select(B)
                for lifts in product(reps,repeat=len(rad)):
                    lift=dict(zip(s,span((0,)+lifts)))
                    gens=[tuple(x+2*y for x,y in zip(vec(r),vec(u))) for r,u in zip(rad,lifts)]
                    def member(t):
                        x,y=t
                        return x in lift and y^lift[x] in B
                    if not all(member(halves(mult(a,b))) for a,b in product(gens,repeat=2)):continue
                    total[label,e,'rings']+=1
                    if e==12 and len(B)<512:continue
                    if e in (8,10) and not any(all(member(t) for t in g) for g in pool):continue
                    total[label,e,'retained']+=1
                    candidates=set(reps[1:])
                    for k in range(len(PLANES)):
                        if not candidates:break
                        good={restriction(x,y^u,k) for x,y in lift.items() for u in B}
                        candidates={v for v in candidates if restriction(0,v,k) in good}
                    if candidates:raise ValueError((label,e,candidates))
        print(label,'checked on pairs of columns',
              sum(total[label,e,'retained'] for e in (6,8,10,12)),'closed')
    return total


def check(rows):
    scalar()
    counts=nonscalar()
    for r in rows:
        if r['residue']!='scalar':
            for k in ('rings','retained'):
                assert counts[r['residue'],int(r['e']),k]==int(r[k])
    print('Independent quotient and pair checks passed.')


if __name__=='__main__':
    import csv
    from pathlib import Path
    with (Path(__file__).resolve().parents[2]/'tests/fixtures/exhaustive.csv').open() as f:
        check(list(csv.DictReader(f)))
