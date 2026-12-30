"""Exact sparse commutator on the original columns, independently of the Taylor argument."""
import csv,sys,io
from pathlib import Path
from collections import Counter
from math import gcd,lcm
from fractions import Fraction
from itertools import product

ROOT=Path(__file__).resolve().parents[1] / 'data'
N=32
LEVELS=(1,2,3,6)

def read(name):
    with (ROOT/(name+'.csv')).open() as source:
        rows=csv.reader(source)
        next(rows)
        return [tuple(map(int,r)) for r in rows]

def clean(row):
    return {i:x for i,x in row.items() if x}

def combine(x,u,y,v):
    result={i:t*u for i,t in x.items()}
    for i,t in y.items():
        result[i]=result.get(i,0)+v*t
        if not result[i]:
            del result[i]
    return result

def null(rows,width,p=0):
    """Columns of the kernel over Q or F_p. Clear denominators individually over Q."""
    pivots={}
    for eq in rows:
        row=clean(eq)
        while row:
            k=max(row)
            if p:
                row=clean({i:v%p for i,v in row.items()})
                if not row:break
                k=max(row)
            if k not in pivots:
                pivots[k]=row
                break
            old=pivots[k]
            row=combine(row,old[k],old,-row[k])
            if not p and row:
                d=gcd(*row.values())
                if d>1:row={i:x//d for i,x in row.items()}
    cols={}
    expr=[]
    for i in range(width):
        if i not in pivots:
            expr.append({i:1})
            cols[i]={i:1}
            continue
        row=pivots[i]
        total={}
        for j,x in row.items():
            if j==i:continue
            for k,a in expr[j].items():total[k]=total.get(k,0)+a*x
        if p:val={k:-x*pow(row[i],-1,p)%p for k,x in total.items()}
        else:val={k:Fraction(-x,row[i]) for k,x in total.items()}
        expr.append(clean(val))
        for k,x in expr[-1].items():cols[k][i]=x
    for col in cols.values():
        denom=lcm(*(x.denominator for x in col.values()))
        yield {i:int(t*denom) for i,t in col.items()}

def reduce_mod(v,basis,p):
    r=clean({i:x%p for i,x in v.items()})
    coeff={}
    while r and min(r) in basis:
        k=min(r)
        w,lift=basis[k]
        coefficient=r[k]*pow(w[k],-1,p)%p
        r=clean({i:x%p for i,x in combine(r,1,w,-coefficient).items()})
        coeff=combine(coeff,1,lift,coefficient)
    return r,coeff

def span(vectors,p):
    basis={}
    for j,v in enumerate(vectors):
        r,c=reduce_mod(v,basis,p)
        if r:basis[min(r)]=r,combine({j:1},1,c,-1)
    return basis

def saturate(integral,p):
    """A dependent residue gives an integral division. Stop at independent residue columns."""
    basis={}
    columns=[]
    divisions=0
    for original in integral:
        v=original
        for _ in range(256):
            r,c=reduce_mod(v,basis,p)
            if r:
                basis[min(r)]=r,combine({len(columns):1},1,c,-1)
                columns.append(v)
                break
            for j,x in c.items():
                # Small representatives help keep subsequent divisions readable.
                y=x%p
                if 2*y>p:y-=p
                if y:v=combine(v,1,columns[j],-y)
            assert v and all(x%p==0 for x in v.values())
            v={i:x//p for i,x in v.items()}
            divisions+=1
        else:raise ArithmeticError('division bound')
    assert len(basis)==len(integral)
    return columns,divisions

def system(children):
    for j,(a,b) in enumerate(children):
        for i in range(N):
            row=Counter([N*a+i,N*b+i])
            for h,pair in enumerate(children):
                n=pair.count(i)
                if n:row[N*j+h]-=n
            yield row

def project(w,projection):
    return clean({2*r+j:sum(w.get(N*t+h,0)*q[r] for h,q in enumerate(projection))
                    for r in range(2) for j,t in enumerate((0,2))})

def image(s):
    data=[r[1:] for r in read('children') if r[0]==s]
    assert [x[0] for x in data]==list(range(N))
    children=[x[1:3] for x in data]
    projection=[x[3:] for x in data]
    return children,projection

def candidate_data(s):
    children,proj=image(s)
    rows=list(system(children))
    rational=list(null(rows,N*N))
    lifted={}
    for p in (2,3):
        linear=list(null(rows,N*N,p))
        saturated,d=saturate(rational,p)
        raw=span([project(w,proj) for w in linear],p)
        exact=span([project(w,proj) for w in saturated],p)
        assert len(exact)==(2 if s%p==0 else 4)
        for w in saturated:
            x,y,z,h=(project(w,proj).get(j,0) for j in range(4))
            assert s%p or ((y+z)%p==0 and (h-x-3*z)%p==0)
        lifted[p]=(saturated,exact,(s,p,len(rational),len(linear),d,len(raw),len(exact)))
    return lifted

def positive_column(children):
    equations=[]
    for i in range(N):
        row=Counter({j:pair.count(i) for j,pair in enumerate(children)})
        row[i]-=2
        equations.append(row)
    v,=null(equations,N)
    assert len(v)==N and min(v.values())>0
    d=gcd(*v.values())
    return [v[i]//d for i in range(N)]

def witness(vectors,coeff,p):
    w={}
    for i,x in coeff.items():
        y=x%p
        if 2*y>p:y-=p
        if y:w=combine(w,1,vectors[i],y)
    return w

def find(target,lifted,children,proj,h,exact):
    wanted=clean(dict(enumerate(target)))
    out={}
    for p,multiplier in ((2,3),(3,-2)):
        if exact:
            vectors,basis,_=lifted[p]
        else:
            vectors=list(null(system(children),N*N,p))
            basis=span([project(w,proj) for w in vectors],p)
        r,c=reduce_mod(wanted,basis,p)
        assert not r
        out=combine(out,1,witness(vectors,c,p),multiplier)
    if exact:
        # Correct the residual multiple of six using the two stationary differences.
        gap=combine(wanted,1,project(out,proj),-1)
        assert all(x%6==0 for x in gap.values())
        for j,(x,y) in enumerate(proj):
            for i in (0,1):
                u=(gap.get(2*i,0)*x+gap.get(2*i+1,0)*y)//6
                pos=j*N+2*i
                out=combine(out,1,{pos:u,pos+1:-u},1)
        assert project(out,proj)==wanted
        alpha=1 # strict positivity in every entry
        alpha=max(alpha,max((-out.get(j,0))//h[j%N]+1 for j in range(N*N)))
        result=[out.get(j,0)+alpha*h[j%N] for j in range(N*N)]
        assert min(result)>0
    else:
        result=[out.get(j,0)%6 for j in range(N*N)]
    return result

def computed():
    ranks=[]
    lifts=[]
    for s in LEVELS:
        children,proj=image(s)
        data=candidate_data(s)
        ranks.extend(t[2] for t in data.values())
        h=positive_column(children)
        for j in range(8):
            exact=j<4
            target=[(1,0,0,1),(0,-1,1,3),(s,0,0,0),(0,s,0,0)][j] if exact else [int(i==j-4) for i in range(4)]
            matrix=find(target,data,children,proj,h,exact)
            for n in range(N):
                col=matrix[N*n:N*(n+1)]
                lifts.append((s,j,n,' '.join(map(str,col))))
    return {'ranks':(['s','p','rational','residual','divisions','raw','integral'],ranks),
            'lifts':(['s','generator','parent','entries'],lifts)}

def check_depth(s):
    children,proj=image(s)
    assert all(tuple(a+b for a,b in zip(proj[l],proj[r]))==proj[i] for i,(l,r) in enumerate(children))
    assert proj[:4]==[(1,0),(-5,0),(0,1),(0,-5)]
    def walk(node,d):
        if node<4:
            yield node,d
        else:
            assert d<N
            for z in children[node]:yield from walk(z,d+1)
    def reached(start):
        out={start}
        for _ in range(N):out.update({v for i in out for v in children[i]})
        return len(out)
    assert all(reached(start)==N for start in range(N))
    record,=[r for r in read('patterns') if r[0]==s]
    _,k,rev0,key0,x,y,rev1,key1,z,w,a,b,c,d,size=record
    assert k*s==6
    for i,(rev,key) in enumerate(((rev0,key0),(rev1,key1))):
        u,v=children[2*i:2*i+2]
        assert u[0]==2*i and v[0]==2*i+1 and u[1]==v[1]
        leaves=list(walk(u[1],0))
        totals=[2-i,1]
        assert Counter(n for n,_ in leaves)==Counter({2*t+j:h*(5-4*j) for t,h in enumerate(totals) for j in (0,1)})
        depths=[sum(r for t,r in leaves if t//2==j) for j in (0,1)]
        assert depths==[[x,y],[z,w]][i]
        shape=[(i,min(k-1,t+1))for t in range(k)]
        for q in (rev,1-rev):
            for _ in range(totals[q]*s-(q==i)):
                key,pos=divmod(key,len(shape))
                t,r=shape[pos]
                shape[pos:pos+1]=[(q,r+l)for l in range(1,k+1)]+[(t,r+k)]
        assert shape==[(t//2,r)for t,r in leaves]
        for j in range(2):
            sums=Counter({e:0 for e in range(k)})
            sums.update(r%k for t,r in leaves if t//2==j)
            if i==j:
                sums[-1%k]-=1
                sums[0]+=1
            assert len(set(sums.values()))==1
    assert (a,b,c,d)==(2*w+2-y,x+1-2*z,1+w-y,1+x-z)
    assert (b+c)%s==0 and (d-a-3*c)%s==0 and gcd(c,s)==1
    assert size==36*k*k
    for r,t,u,v in product(range(6),repeat=4):
        commute=((b*u-c*t)%6==0 and (b*(r-v)+t*(d-a))%6==0 and (c*(v-r)+u*(a-d))%6==0)
        assert commute==((t+u)%s==0 and (v-r-3*u)%s==0)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for s in LEVELS:check_depth(s)
    for name,(header,rows) in computed().items():
        buf=io.StringIO()
        csv.writer(buf,lineterminator='\n').writerows([header,*rows])
        data=buf.getvalue().encode()
        file=ROOT/(name+'.csv')
        if sys.argv[1:]==['--record']:
            with file.open('xb') as f:f.write(data)
        else:
            assert not sys.argv[1:]
            assert file.read_bytes()==data,name
        print('PASS',name,len(rows),'rows recomputed from all four child matrices')
