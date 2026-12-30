"""Construct the exact binary table from a weighted direction basis in Smith coordinates."""
from collections import defaultdict
from math import comb, isqrt
import argparse
import sys

LIMIT = 250000


def mm(a, b):
    return [[sum(x*y for x, y in zip(r, c, strict=True)) for c in zip(*b,strict=True)] for r in a]


def independent(rows, p):
    basis = {}
    for vector in rows:
        v = list(vector)
        for j, w in sorted(basis.items()):
            v = [(x-v[j]*y)%p for x, y in zip(v,w,strict=True)]
        pivot = next((i for i,x in enumerate(v) if x%p), None)
        if pivot is None:
            return False
        basis[pivot] = [x*pow(v[pivot],-1,p)%p for x in v]
    return True


def prescription(m, M, axes):
    if not 1<=m<=M or M%m:
        raise ValueError("require positive Smith periods m dividing M")
    if M>LIMIT:
        raise ValueError("period exceeds the example program's output limit")
    groups=defaultdict(list)
    for p,length,r,y,z in axes:
        if not 2<=p<=m or m%p or any(p%i==0 for i in range(2,isqrt(p)+1)):
            raise ValueError("each prime must divide the smaller period")
        if not 1<=length<=m.bit_length():
            raise ValueError("invalid positive length")
        groups[p].append((length,(r,y,z)))
    n=1
    target=[[0]*2 for _ in range(6)]
    for p,group in sorted(groups.items()):
        group.sort(reverse=True)
        if len(group)>3 or not independent([v for _,v in group],p):
            raise ValueError("directions must be independent modulo their prime")
        b=sum(k for k,_ in group)
        modulus=p**b
        if m%modulus:
            raise ValueError("total length exceeds the available depth")
        n*=modulus
    for p, group in groups.items():
        b=sum(k for k,_ in group)
        M0=p**b
        factor=(n//M0)*pow(n//M0,-1,M0)
        for k,(length,(r,y,z)) in enumerate(group):
            b-=length
            for i,row in enumerate(((0,-y),(-z,r))):
                for j,entry in enumerate(row):
                    target[2*k+i][j]=(target[2*k+i][j]+entry*factor*p**b)%n
    return n,target


def series(depth):
    return [1,-depth,comb(depth+1,2),-comb(depth+2,3)]


def shape(m, M, n):
    d=m//n
    s=3*(n-1)
    q=2
    while (n*(q-1)-1-3*s)*d < s*(d+2*n)+1:
        q+=1
    if 2+m*(2*q+1)+M*(2*q-1)>LIMIT:
        raise ValueError("more than 250000 types in this construction, try smaller periods")
    return d,s,q,[[q,q+1],[q-1,q]]


def make(m, M, axes):
    n,target=prescription(m,M,axes)
    graph=[None]*4
    def node(a,b):
        graph.append((a,b))
        return len(graph)-1
    if m==1:
        if M+6>LIMIT:
            raise ValueError("too many types for this example program")
        x=node(0,2)
        w=3
        for _ in range(M):
            w=node(3,w)
        y=node(1,w)
        graph[:4]=[(0,x),(1,x),(2,y),(3,y)]
        return graph, []
    d,s,q,N=shape(m,M,n)
    # Before the right multiplication by N inverse, target coefficients are target times N.
    desired=mm(target,N)
    divisor=[sum(series(t)[k] for t in range(d)) for k in range(4)]
    def build(changes):
        del graph[4:]
        bands=[[[0]*4 for _ in range(2)] for _ in range(2)]
        for j in range(2):
            offset=int(d>1)
            segments=[]
            for i,period in enumerate((m,M)):
                width=d*((period//d)*N[i][j]-int(i==j)-3*s)
                reserve={}
                pos=0
                for r in range(3):
                    for k in range(n-1):
                        pos+=(r-offset-pos)%(2*n)
                        assert pos+d<=width
                        for index in range(pos,pos+d):
                            reserve[index]=(k<changes[i][j][r])
                        pos+=d
                segments.append((i,width,reserve))
                offset+=width
            primed=[N[i][j] for i in range(2)]
            def leaf(i):
                prime=int(primed[i]>0)
                primed[i]-=prime
                return 2*i+prime
            arm=leaf(j)
            for i,width,reserve in reversed(segments):
                for pos in reversed(range(width)):
                    if pos not in reserve:
                        twig=leaf(i)
                    elif reserve[pos]:
                        twig=node(leaf(i),node(leaf(i),node(leaf(i),leaf(i))))
                    else:
                        twig=node(node(leaf(i),leaf(i)),node(leaf(i),leaf(i)))
                    arm=node(twig,arm)
            if d>1:
                tail=leaf(j)
                for _ in range(d-2):
                    tail=node(leaf(j),tail)
                arm=node(arm,tail)
            assert primed==[0,0]
            graph[2*j:2*j+2]=[(2*j,arm),(2*j+1,arm)]
            stack=[(arm,0)]
            while stack:
                v,depth=stack.pop()
                if v>=4:
                    stack.extend((w,depth+1) for w in graph[v])
                else:
                    for k,t in enumerate(series(depth)):
                        bands[v//2][j][k]+=t
        for i in range(2):
            for j in range(2):
                row=bands[i][j]
                row[1]-=int(i==j)
                for k in range(4):
                    value=row[k]-sum(divisor[l]*row[k-l] for l in range(1,k+1))
                    assert value%d==0
                    row[k]=value//d
        return bands
    changes=[[[0]*3 for j in range(2)] for i in range(2)]
    current=build(changes)
    for i in range(2):
        for j in range(2):
            u,v,w=[(desired[2*k+i][j]-current[i][j][k+1])%n for k in range(3)]
            # Solve -a-b-c=u, 5a+6b+7c=v, -14a-20b-27c=w.
            c=(14*u-6*(v+5*u)-w)%n
            b=(v+5*u-2*c)%n
            changes[i][j]=[(-u-b-c)%n,b,c]
    result=build(changes)
    for i in range(2):
        for j in range(2):
            assert result[i][j][0]==(m,M)[i]//d*N[i][j]
            assert all((result[i][j][k+1]-desired[2*k+i][j])%n==0 for k in range(3))
    assert len(graph)==2+m*(2*q+1)+M*(2*q-1)
    return graph, changes


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m",type=int)
    parser.add_argument("M",type=int)
    parser.add_argument("--axis",nargs=5,type=int,metavar=("PRIME","LENGTH","R","Y","Z"),
                        action="append",default=[])
    parser.add_argument("--emit",action="store_true",help="write parent and both children as CSV")
    args=parser.parse_args()
    try:
        table,switches=make(args.m,args.M,args.axis)
    except ValueError as error:
        parser.error(str(error))
    print(f"{len(table)} types. Switch counts by packet and tree: {switches}",file=sys.stderr)
    if args.emit:
        print("parent,left,right")
        for index,pair in enumerate(table):
            print(index,*pair,sep=",")
