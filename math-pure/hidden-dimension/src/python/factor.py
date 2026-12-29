"""Exact partial prefix data with any prescribed nontrivial denominator factor.
Run without arguments for a test ledger, with Q for a machine-readable instance.
"""
from math import isqrt
from collections import defaultdict
import json
import sys

def pattern(Q,m,rows):
    """Fold multiplier Q into rows by m stages. Odd rows put the output on the right."""
    assert type(Q) is int and m>=1 and rows>=1 and 1<=Q<=1<<(m*rows)
    R,C=12*rows+1,8*m+9
    z={}
    rectangles=[]
    stages=[]
    def add(row,col,r,c,step):
        assert r[0]==r[-1]==c[0]==c[-1]==0
        for i,rv in enumerate(r):
            for j,cv in enumerate(c):
                key=row+i,col+step*j
                assert 0<key[0]<R and 0<key[1]<C
                if key in z:
                    assert z[key]==rv+cv,(key,z[key],rv+cv)
                z[key]=rv+cv
        rectangles.append((row,min(col,col+step*(len(c)-1)),len(r)-1,len(c)-1))
    b=1
    for t in range(rows*m):
        a,k=divmod(t,m)
        i=1+12*a
        step=(-1)**a
        j=(4 if step==1 else C-5)+8*k*step
        bit=((2**(rows*m)-Q)>>(rows*m-t-1))&1
        w=bit-b
        stages.append((i,j,step,bit,b,w,b-w))
        add(i,j,[0,1,0,b,0,b,bit,b,0,b,0],[0,-1,-b,0],step)
        add(i+5,j+2*step,[0,w,0],[0,b,0],step)
        add(i,j+3*step,[0,1,0,b,0],[0,0],step)
        add(i,j+4*step,[0,1,0,b,0,0,w,0,w,b,w,0],[0,-b,-w,0],step)
        add(i+8,j+6*step,[0,b-w,0],[0,w,0],step)
        add(i,j+7*step,[0,1,0],[0,0],step)
        b-=w
    assert b==Q
    for a in range(rows-1):
        i,j,step,_,_,_,v=stages[(a+1)*m-1]
        end=j+8*step
        add(i,end,[z.get((i+h,end),0) for h in range(23)],[0,-1,-v,0],step)
    return R,C,z,rectangles,stages

def construct(Q):
    if type(Q) is not int or Q<2:
        raise ValueError("Q must be an integer at least 2")
    m=isqrt((Q-1).bit_length()-1)+1
    R,C,z,rectangles,stages=pattern(Q,m,m)
    X={}
    for i in range(1,R+1):
        for j in range(1,C+1):
            x=(z.get((i,j),0)-z.get((i-1,j),0)-z.get((i,j-1),0)+z.get((i-1,j-1),0))%Q
            if x:X[i,j]=x
    X[R+1,C+1]=Q
    P=defaultdict(int)
    for i in range(1,R+2):
        for j in range(1,C+2):
            P[i,j]=P[i-1,j]+P[i,j-1]-P[i-1,j-1]+X.get((i,j),0)
            assert (P[i,j]-z.get((i,j),0))%Q==0
    assert P[2,4]%Q==1
    for i,j,height,width in rectangles:
        for h in (0,height):
            for k in (0,width):
                assert P[i+h,j+k]%Q==0
        assert P[i,j]+P[i+height,j+width]==P[i+height,j]+P[i,j+width]
    rows=[(P[i,C+1]-P[i-1,C+1])//Q for i in range(1,R+2)]
    cols=[(P[R+1,j]-P[R+1,j-1])//Q for j in range(1,C+2)]
    M=sum(rows)
    assert M==sum(cols) and rows[-1]==cols[-1]==1 and M<=R*C+1
    obs={(i,j):v//Q for (i,j),v in P.items() if i and j and v%Q==0}
    return dict(m=m,R=R+1,C=C+1,n=R+C+2,Q=Q,M=M,D=4*M,stages=stages,
                x=X,obs=obs,P=P,rows=rows,cols=cols,rectangles=rectangles,z=z)

def export(a):
    doc={k:a[k] for k in ('Q','m','R','C','n','M','D','rows','cols','stages','rectangles')}
    for key in ('x','obs'):
        doc[key]=[[i,j,v] for (i,j),v in sorted(a[key].items())]
    return doc

def ledger():
    print('Q\tside\tlevels\tobserved_prefixes\thidden_prefixes\tvisible_D\tminimum_d\tpermutation_grid_M\tminimum_N')
    for q in sorted(set(range(2,258))|{511,512,513,997,1000,1024,4093,10007,65535,65536,65537,10**9,2**64,2**81+7,2**144,10**60,2**256,2**512+19,2**1024}):
        a=construct(q)
        H=a['R']*a['C']-len(a['obs'])
        assert (q-1).bit_length()<=H
        print(q,a['m'],a['n'],len(a['obs']),H,a['D'],q*a['D'],a['M'],q*a['M'],sep='\t')

if __name__=='__main__':
    if len(sys.argv)==1:
        ledger()
    else:
        doc=export(construct(int(sys.argv[1])))
        print(json.dumps(doc,separators=(',',':')))
