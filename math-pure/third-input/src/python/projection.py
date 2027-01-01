"""Exact rational nullspace followed by prime saturation and a quotient readout."""
from fractions import Fraction
from math import lcm,prod
from itertools import product


def reduce_rows(rows, p=None):
    """Return reduced nonzero rows and their pivot columns, over Q or F_p."""
    d={}
    for source in rows:
        r=[x%p for x in source] if p else list(map(Fraction,source))
        for i,s in d.items():
            if r[i]:
                a=r[i]
                r=[x-a*y for x,y in zip(r,s)]
                if p:r=[x%p for x in r]
        k=next((i for i,x in enumerate(r) if x),None)
        if k is None:continue
        r=[x*pow(r[k],-1,p)%p for x in r] if p else [x/r[k] for x in r]
        for j,s in d.items():
            if s[k]:
                z=[x-s[k]*y for x,y in zip(s,r)]
                d[j]=[x%p for x in z] if p else z
        d[k]=r
    return d


def kernels(eq,n,p=None):
    d=reduce_rows(eq,p)
    for i in range(n):
        if i in d:continue
        v=[0]*n
        v[i]=1
        for k,r in d.items():
            v[k]=(-r[i])%p if p else -r[i]
        m=lcm(*(x.denominator for x in v))
        yield [int(x*m) for x in v]


def projection(coeff,p,b):
    # Inputs are monic, in ascending order with the identity suppressed.
    n=len(coeff)*3
    T=[[int(i==j+3) if j<n-3 else -coeff[i//3][3*(i%3)+j-n+3]
        for j in range(n)] for i in range(n)]
    eq=[]
    for i,j in product(range(n),repeat=2):
        r=[0]*(n*n)
        for k in range(n):
            r[n*i+k]+=T[k][j]
            r[n*k+j]-=T[i][k]
        eq.append(r)
    M=list(kernels(eq,n*n))
    # A nontrivial relation modulo p lets one replace one basis vector
    # by a p-th part, lowering the index valuation by exactly one.
    while (dep:=next(kernels(zip(*M),len(M),p),None)) is not None:
        j=next(i for i,z in enumerate(dep) if z)
        v=[sum(x*y for x,y in zip(col,dep)) for col in zip(*M)]
        assert all(x%p==0 for x in v)
        M[j]=[x//p for x in v]
    assert all(sum(x*y for x,y in zip(row,v))==0 for row in eq for v in M)
    first=[[r[i*n+j] for i,j in product(range(3),repeat=2)] for r in M]
    scale=p**(b-1)
    B=[[1,0,0,0,1,0,0,0,1]]
    for r in first:
        v=[x-int(j%4==0)*r[0] for j,x in enumerate(r)]
        assert all(x%scale==0 for x in v)
        B.append([x//scale%p for x in v])
    return len(M), list(reduce_rows(B,p).values())


def adjugate(coef,p):
    def m(a,b,c,d):
        return a[3*b+c]*d
    n=len(coef)
    return [[sum(m(coef[u],(j+1)%3,(i+1)%3,coef[k-u][3*((j+2)%3)+(i+2)%3])
               -m(coef[u],(j+1)%3,(i+2)%3,coef[k-u][3*((j+2)%3)+(i+1)%3])
               for u in range(n) if 0<=k-u<n)%p
             for i,j in product(range(3),repeat=2)] for k in range(2*n-1)]


def normals(B,p):
    return list(kernels(([r[j%3*3+j//3] for j in range(9)] for r in B),9,p))


def planes(U,V,p):
    assert len(reduce_rows(U+V,p))>min(len(U),len(V))
    count=0
    for i in range(3):
        for tail in product(range(p),repeat=2-i):
            row=[0]*i+[1]+list(tail)
            corrections=[[row[j%3]*int(j//3==k) for j in range(9)] for k in range(3)]
            # Equal images in the quotient by maps vanishing on the plane.
            assert reduce_rows(U+corrections,p)==reduce_rows(V+corrections,p)
            count+=1
    return count


def discr_check(C,p):
    # Nonzero discriminant certified by a square-free reduction.
    # Compute det F by interpolation over an auxiliary prime.
    def det(z):
        a,b,c,d,e,f,g,h,i=z
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    def trim(z):
        while z and not z[-1]:z.pop()
        return z
    def rem(a,b):
        a=a[:]
        while len(a)>=len(b):
            q=a[-1]*pow(b[-1],-1,p)%p
            for j in range(1,len(b)+1):a[-j]=(a[-j]-q*b[-j])%p
            trim(a)
        return a
    n=3*len(C)
    mat=[]
    for x in range(n+1):
        entries=[int(i%4==0)*x**len(C)+sum(t[i]*x**k for k,t in enumerate(C)) for i in range(9)]
        mat.append([x**j for j in range(n+1)]+[det(entries)])
    pol=reduce_rows(mat,p)
    a=[pol[i][-1] for i in range(n+1)]
    assert a[-1]==1 and len(pol)==n+1
    b=trim([(i+1)*u%p for i,u in enumerate(a[1:])])
    while b:a,b=b,rem(a,b)
    return len(a)==1
