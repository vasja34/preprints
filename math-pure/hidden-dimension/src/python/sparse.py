"""Construct an optimal law for the last cutoff by support-preserving steps."""
from fractions import Fraction
from math import factorial
from collections import defaultdict
from random import Random


def coordinates(n):
    return [(a,b) for a in range(1,n+1) for b in range(a,n+1)]


def parameters(n,m):
    slots=[0]*(n+1)
    for (i,j),x in m.items():
        slots[i]+=x if i==j else 2*x
    slack=slots[:]
    defect=slots[:]
    for (i,j),x in m.items():
        if i!=j:
            slack[j]-=x
            if i+1==j:
                defect[j]-=x
    return slack,defect,m.get((n,n),0)-sum(defect[2:])


def decompose(n,raw):
    """Emit positive intensities and sparse integer arrays. Total need not be 1/2."""
    if type(n)!=int or n<1 or set(raw)-set(coordinates(n)) or any(x<0 for x in raw.values()):
        raise ValueError("Use nonnegative triangular entries and a positive level count.")
    m={k:Fraction(x) for k,x in raw.items() if x}
    e,b,h=parameters(n,m)
    if min(e)<0:
        raise ValueError("The requests for children exceed the available slots.")
    skips=[[] for j in range(n+1)]
    for i,j in m:
        if i+1<j:
            skips[j].append(i)
    law=[]
    while m:
        if len(law)>=n*(n+1)//2:
            raise ArithmeticError("A step did not decrease the dimension of the face.")
        use_full=h>0
        lower=next((i for i in range(1,n) if (i,i) in m),None)
        root=n if use_full or h==0 and (n,n) in m or lower is None else lower
        special=0
        if not use_full and root==n:
            candidates=[j for j in range(2,n+1) if b[j]>0]
            special=min(candidates) if not h else max(candidates)
        atom=defaultdict(int)
        atom[root,root]=1
        pending=[0]*(n+1)
        pending[root]=1
        def branch(i,j,z):
            if z:
                assert 0<i<j and (i,j) in m
                atom[i,j]+=z
                pending[i]+=2*z
        for j in range(root,1,-1):
            slots=pending[j]
            if not slots:
                continue
            if use_full or root==n and (j>special or h==0) and j!=special:
                branch(j-1,j,slots)
                continue
            loss=1 if not h and j==special else slots
            if j==special:
                branch(j-1,j,slots-loss)
            if e[j]:
                continue
            while skips[j] and (skips[j][-1],j) not in m:
                skips[j].pop()
            choice=skips[j][-1] if skips[j] else j-1
            assert j!=special or choice!=j-1
            branch(choice,j,loss)
        u,v,z=parameters(n,atom)
        assert min(u)>=0 and z<=int(use_full) and (h or z==0)
        ratios=[m[key]/val for key,val in atom.items()]
        ratios.extend(Fraction(e[j],u[j]) for j in range(1,n+1) if u[j])
        if h*z>0:
            ratios.append(Fraction(h,z))
        q=min(ratios)
        assert q>0
        law.append((q,dict(atom)))
        for key,value in atom.items():
            m[key]-=q*value
            if not m[key]:
                del m[key]
        for j in range(1,n+1):
            e[j]-=q*u[j]
            b[j]-=q*v[j]
        h-=q*z
    return law


def sharp(n,positive=False):
    labels=coordinates(n)
    base=1+factorial(len(labels)-1)*(2**n)**(len(labels)-1)
    raw={(i,j):(2*n if i==j else 1)+Fraction(1,base**t)
         for t,(i,j) in enumerate(labels,1)}
    if positive:
        raw[n,n]+=3*n*n
        for j in range(n,1,-1):
            raw[j-1,j]+=3*n*n*2**(n-j)
    total=2*sum(raw.values())
    return {k:v/total for k,v in raw.items()}


def check(n,raw):
    # A separate verifier reads the emitted multiplicities, without the greedy state.
    law=decompose(n,raw)
    reconstructed=defaultdict(Fraction)
    cost=0
    for q,atom in law:
        assert q>0 and all(type(x)==int and x>0 for x in atom.values())
        assert sum(x for (i,j),x in atom.items() if i==j)==1
        for j in range(1,n+1):
            row=sum(x for (a,_),x in atom.items() if a==j)
            col=sum(x for (_,b),x in atom.items() if b==j)
            assert col<=2*row
        assert sum(atom.values())<=2**(n-1)
        for k,v in atom.items():
            reconstructed[k]+=q*v
        if sum(atom.values())==2**(n-1):
            cost+=q
    assert dict(reconstructed)=={k:v for k,v in raw.items() if v}
    deficit=sum(2*sum(x for (a,b),x in raw.items() if a==j)
                -raw.get((j,j),0)-raw.get((j-1,j),0) for j in range(2,n+1))
    assert cost==max(0,raw.get((n,n),0)-deficit)
    return len(law)


def tests():
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from tail import trees
    rng=Random(101)
    assert check(3,dict(zip(coordinates(3),[0,3,0,1,1,2],strict=True)))==3
    assert check(2,{(2,2):1,(1,2):1})==1
    for m in [{(1,2):1},{(2,1):2},{(1,1):-1}]:
        try:
            decompose(2,m)
        except ValueError:
            continue
        raise AssertionError("Bad input accepted")
    examined=0
    for n in range(1,7):
        cells,t=trees(n)
        for atom in t:
            check(n,dict(zip(cells,atom,strict=True)))
            examined+=1
        full=max(t,key=sum)
        for _ in range(40):
            selected=[rng.choice(t) for _ in range(5)]
            combined=dict(zip(cells,map(sum,zip(*selected,strict=True)),strict=True))
            check(n,combined)
            h=parameters(n,combined)[2]
            if h<0:
                for extra in [0,1]:
                    check(n,{k:v+(extra-h)*a for (k,v),a in zip(combined.items(),full,strict=True)})
        assert check(n,sharp(n))==n*(n+1)//2
        if n>=3:
            raw=sharp(n,True)
            assert parameters(n,raw)[2]>0>parameters(n,sharp(n))[2]
            assert check(n,raw)==n*(n+1)//2
    print("Greedy last cutoff",examined,"tree inputs, ten sharp rational inputs and mixed scores")


if __name__=='__main__':
    tests()
