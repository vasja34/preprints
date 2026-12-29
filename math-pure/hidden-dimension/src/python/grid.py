"""A square grid of prefix constraints. All computations use integers."""
from collections import defaultdict
from math import gcd
import json
import sys

HALF = [
    [0, -1, -1, 0, -1, -2],
    [1,  0,  0, 1,  0, -1],
    [1,  0,  1, 2,  1,  0],
    [0, -1,  0, 1,  0, -1],
    [0,  0, -1, 0,  0, -1],
    [0,  0,  0, 1,  1,  0],
]

def tile():
    z = {(i,j):HALF[abs(i)][j] for i in range(-5,6) for j in range(6)}
    for j, step, val, end in [(0,-1,1,0), (5,1,-2,2)]:
        z[-7,j] = val
        for i in range(-8,end+1):
            z[i,j+step] = z.get((i,j),0)-val
            z[i,j+2*step] = z.get((i,j),0)
    return {(i+7,j+2):v for (i,j),v in z.items() if v}

def layout(m):
    """Vertical bends negate twice. Indices start at 1. Empty sites have value 0."""
    assert type(m) is int and m >= 1
    patch = tile()
    z, parts, axis = {}, [], []
    def put(i,j,v):
        assert (i,j) not in z or z[i,j]==v
        z[i,j]=v
    def rect(i,j,r,s):
        parts.append((i,j,r,s))
    for a in range(m):
        i=2+15*a
        direction=(-1)**a
        for b in range(m):
            j = 5 if direction==1 else 10*m+4
            j += direction*10*b
            v=(-2)**(a*m+b)
            axis.append((i,j,v))
            for (u,w),val in patch.items():
                put(i+u,j+direction*w,val*v)
            for u,w,h,k in [(-1,0,8,2),(-1,7,10,2)]:
                rect(i+u,min(j+direction*w,j+direction*(w+k)),h,k)
            if b:
                rect(i-1,min(j,j-direction),2,1)
        if a<m-1:
            # The two turn squares share the vertical straight run.
            x=j+11*direction
            for t in (i,i+15):
                put(t,x-1,-2*v)
                put(t,x+1,-2*v)
                put(t-1,x,2*v)
                put(t+1,x,2*v)
                rect(t-1,x-1,2,2)
                rect(t-1,min(x-direction,x-2*direction),2,1)
            for t in range(i+1,i+15):
                put(t,x,2*v)
            rect(i+1,x-1,13,2)
    R,C = 15*m,10*m+8
    assert all(0<i<R and 0<j<C for (i,j) in z)
    return R,C,z,parts,axis

def diff(z,i,j):
    return z.get((i,j),0)-z.get((i-1,j),0)-z.get((i,j-1),0)+z.get((i-1,j-1),0)

def instance(m):
    R,C,z,parts,axis=layout(m)
    Q=1<<(m*m)
    x={(i,j):diff(z,i,j)%Q for i in range(1,R+1) for j in range(1,C+1)}
    # A separate visible unit makes the denominator exact.
    x[R+1,C+1]=Q
    for i,j,r,s in parts:
        assert all(z.get((a,b),0)==0 for a in (i,i+r) for b in (j,j+s))
        assert all(x[a,b]==0 for a in range(i+1,i+r+1) for b in range(j+1,j+s+1))
    for i,j,v in axis:
        d=1 if j%10==5 else -1
        assert z[i,j]==v and z[i,j+9*d]==-2*v
        for sign in (-1,1):
            y=lambda a,b:z.get((i+7+sign*a,j+d*(b+2)),0)
            for a in range(5):
                for b in range(5):
                    if (a<3 and b<3 and (a,b)!=(1,1)) or (a>=2 and b>=2 and (a,b)!=(3,3)) or (a<2 and b>=3):
                        assert y(a,b)+y(a+1,b+1)==y(a+1,b)+y(a,b+1)
    R+=1; C+=1
    P=defaultdict(int); rows=[]; cols=[]
    for i in range(1,R+1):
        for j in range(1,C+1):
            P[i,j]=P[i-1,j]+P[i,j-1]-P[i-1,j-1]+x.get((i,j),0)
            assert (P[i,j]-z.get((i,j),0))%Q==0
        row=P[i,C]-P[i-1,C]
        assert row%Q==0
        rows.append(row//Q)
    for j in range(1,C+1):
        col=P[R,j]-P[R,j-1]
        assert col%Q==0
        cols.append(col//Q)
    M=sum(rows)
    assert sum(cols)==M and rows[-1]==cols[-1]==1 and M>1
    assert gcd(P[axis[0][:2]],Q)==1
    assert P[axis[-1][0],axis[-1][1]+9*(1 if m%2 else -1)]%Q==0
    observations={(i,j):v//Q for (i,j),v in P.items() if i and j and v%Q==0}
    return dict(m=m,R=R,C=C,Q=Q,M=M,D=4*M,n=R+C,z=z,x=x,rows=rows,cols=cols,
                obs=observations,axis=axis,P=P)

def summary(m):
    a=instance(m)
    return [m,a['n'],a['M'],a['D'],len(a['obs']),a['Q'],a['Q']*a['D']]

if __name__=='__main__':
    print('side\tlevels\tpermutation_grid\tvisible_denominator\tprefix_count\tinflation\tminimum_dimension')
    for m in list(range(1,11))+[12,16,20,24,32]:
        print(*summary(m),sep='\t')
