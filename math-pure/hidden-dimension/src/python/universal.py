"""Universal completion by rectangles. No numerical optimization.
Run directly to replay. With argument example, emit the 3,5 fixture.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
import sys

def unit(i):
    return Counter({i:1})
def sub(a,b):
    r=a.copy()
    r.subtract(b)
    return Counter({k:v for k,v in r.items() if v})
def value(a,x):
    return sum(v*x[i] for i,v in a.items())

def make(n,gates,fixed,U=1):
    """Coordinates 0..n-1. Each (x,y,z) specifies x-y=z."""
    assert n>=1 and U>=1 and all(0<=j<n and 0<=f<=U for j,f in fixed.items())
    assert all(0<=v<n for g in gates for v in g)
    k=2*n
    R,C=k+6,7*max(len(gates),1)+1
    zero=Counter()
    W=[unit(j//2) if j%2 else zero for j in range(k+1)]
    h={(i+1,1):r for i,r in enumerate(W)}
    free=set()
    boxes=[]
    def add(row,col,profile,offsets):
        assert profile[0]==profile[-1]==offsets[0]==offsets[-1]==zero
        for i,r in enumerate(profile):
            for j,c in enumerate(offsets):
                loc=(row+1+i,col+j)
                new=sub(r,c)
                assert h.get(loc,new)==new
                h[loc]=new
                if i and j:free.add(loc)
        boxes.append((row+1,col,row+len(profile),col+len(offsets)-1))
    pins={(2*i+2,1):v for i,v in fixed.items()}
    for t,(a,b,c) in enumerate(gates):
        x,y,z=unit(a),unit(b),unit(c)
        j=1+7*t
        if t:add(0,j-1,W,[zero,zero])
        add(0,j,W+[y,x,y,zero],[zero,x,y,zero])
        add(k+1,j+2,[zero,sub(x,y),zero],[zero,sub(zero,y),zero])
        add(0,j+3,W,[zero,zero])
        add(0,j+4,W+[zero,sub(x,y),zero],[zero,z,zero])
        pins[k+3,j+5]=0
    cells=list(product(range(1,R+1),range(1,C+1)))
    for key in cells:
        if not h.get(key):pins[key]=0
    base={key:0 if key in free else 5*U for key in cells}
    for i in range(n):
        base[2*i+2,1]=0
        base[2*i+3,1]=U
    def integrate(X):
        P={}
        for i,j in cells:
            P[i,j]=X[i,j]+P.get((i-1,j),0)+P.get((i,j-1),0)-P.get((i-1,j-1),0)
        return P
    baseP=integrate(base)
    obs={key:baseP[key]+rhs for key,rhs in pins.items()}
    for a,b,c,d in boxes:
        assert obs[a,b]+obs[c,d]==obs[c,b]+obs[a,d]
    assert all((i,C) in obs for i in range(1,R+1)) and all((R,j) in obs for j in range(1,C+1))
    return dict(R=R,C=C,n=n,base=base,baseP=baseP,M=baseP[R,C],h=h,obs=obs,free=free,boxes=boxes,
                U=U,fixed=fixed,gates=gates,cells=cells)

def lift(a,x,scale=1):
    assert len(x)==a['n'] and all(0<=v<=scale*a['U'] for v in x)
    P={u:scale*v+value(a['h'].get(u,{}),x) for u,v in a['baseP'].items()}
    X={(i,j):P[i,j]+P.get((i-1,j-1),0)-P.get((i-1,j),0)-P.get((i,j-1),0) for i,j in a['cells']}
    assert min(X.values())>=0
    assert all(X[key]==0 for key in a['free'])
    fixed=all(P[key]==scale*v for key,v in a['obs'].items())
    gates=all(x[i]==scale*v for i,v in a['fixed'].items()) and all(x[i]-x[j]==x[k] for i,j,k in a['gates'])
    assert gates==fixed
    assert list(x)==[X[2*i+2,1] for i in range(a['n'])]
    return X if fixed else None

def check_inverse(a):
    # Eliminate over the rationals. Use only observed prefix equalities and
    # zero rectangles, then compare the projected equations with the input.
    order={u:r for r,u in enumerate([(2*i+2,1) for i in range(a['n'])])}
    for u in a['cells']:
        if u not in order:order[u]=len(order)
    def reduce(rows):
        pivots={}
        for row in rows:
            while row:
                key=max(row)
                if key<0:return None
                f=row[key]
                if key not in pivots:
                    pivots[key]={k:F(v,f) for k,v in row.items()}
                    break
                for j,v in pivots[key].items():
                    row[j]=row.get(j,0)-v*f
                    if not row[j]:del row[j]
        for k in sorted(pivots):
            r=pivots[k]
            for j in list(r):
                if j!=k and j in pivots:
                    f=r[j]
                    for l,v in pivots[j].items():
                        r[l]=r.get(l,0)-f*v
                        if not r[l]:del r[l]
        return pivots
    def fixed(k,c):return {k:1,-1:-c} if c else {k:1}
    eq=[fixed(order[u],v-a['baseP'][u]) for u,v in a['obs'].items()]
    for i,j in sorted(a['free']):
        eq.append({order[i,j]:1,order[i-1,j-1]:1,order[i-1,j]:-1,order[i,j-1]:-1})
    basis=reduce(eq)
    small=reduce([fixed(k,c) for k,c in a['fixed'].items()]+[sub(sub(unit(i),unit(j)),unit(k)) for i,j,k in a['gates']])
    if small is None:
        assert basis is None
        return -1
    assert len(basis)==len(order)-a['n']+len(small)
    assert {k:r for k,r in basis.items() if k<a['n']}==small
    return a['n']-len(small)

def semigroup():
    return make(8,[(2,0,0),(3,2,0),(4,1,1),(5,4,4),(6,5,1),(7,3,6)],{7:1})

def run():
    print('case\trows\tcols\tD\tprescribed\tdegrees_of_freedom\tscale\tcount')
    for name,a,dim in [('interval',make(1,[],{}),1),('triangle',make(4,[(2,0,1),(3,2,0)],{}),2),
                       ('half',make(2,[(1,0,0)],{1:1}),0),('inconsistent',make(2,[(1,0,0)],{0:1,1:1}),-1)]:
        assert check_inverse(a)==dim
        for scale in range(1,7):
            count=sum(lift(a,x,scale) is not None for x in product(range(scale+1),repeat=a['n']))
            assert count=={'interval':scale+1,'triangle':sum(scale+1-2*i for i in range(scale//2+1)),
                           'half':int(scale%2==0),'inconsistent':0}[name]
            print(name,a['R'],a['C'],4*a['M'],len(a['obs']),dim,scale,count,sep='\t')
    a=semigroup()
    assert check_inverse(a)==1
    for scale in range(1,61):
        count=0
        for y in range(scale//5+1):
            if (scale-5*y)%3:continue
            x=(scale-5*y)//3
            table=lift(a,[x,y,2*x,3*x,2*y,4*y,5*y,scale],scale)
            assert table is not None and sum(table.values())==scale*a['M']
            count+=1
        assert bool(count)==(scale not in {1,2,4,7})
        print('3x+5y=1',a['R'],a['C'],4*a['M'],len(a['obs']),1,scale,count,sep='\t')
    edge0=lift(a,[F(1,3),0,F(2,3),1,0,0,0,1])
    edge1=lift(a,[0,F(1,5),0,0,F(2,5),F(4,5),1,1])
    assert edge0 and edge1 and edge0!=edge1
if __name__=='__main__':
    if len(sys.argv)==1:run()
    else:
        assert sys.argv[1:] == ['example']
        a=semigroup()
        witness=lift(a,[1,0,2,3,0,0,0,3],3)
        print(json.dumps(dict(rows=a['R'],cols=a['C'],M=a['M'],denominator=4*a['M'],
               individual_prefixes=[[i,j,v] for (i,j),v in sorted(a['obs'].items())],
               three_times_witness=[[i,j,v] for (i,j),v in sorted(witness.items()) if v]),
               separators=(',',':')))
