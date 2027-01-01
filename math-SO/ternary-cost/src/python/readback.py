"""Recover integral relations and stationary images without component data."""
import csv,heapq
if not __debug__:raise SystemExit("Enable assertions")

def smith(M):
    """Elementary operations. Left rows track a saturated kernel basis."""
    a=[row[:] for row in M]
    m,n=len(a),len(a[0])
    s=[[int(i==j) for j in range(m)] for i in range(m)]
    def plus(i,j,k):
        for matrix in a,s:
            matrix[i]=[x+k*y for x,y in zip(matrix[i],matrix[j])]
    for k in range(min(m,n)):
        if not any(any(row[k:]) for row in a[k:]):break
        while True:
            _,r,c=min((abs(a[i][j]),i,j) for i in range(k,m) for j in range(k,n) if a[i][j])
            for t in (a,s):t[k],t[r]=t[r],t[k]
            for row in a:row[k],row[c]=row[c],row[k]
            p=a[k][k]
            for i in range(k+1,m):plus(i,k,-(a[i][k]//p))
            if any(row[k] for row in a[k+1:]):continue
            for j in range(k+1,n):
                q=a[k][j]//p
                for row in a:row[j]-=q*row[k]
            if any(a[k][k+1:]):continue
            bad=next((i for i in range(k+1,m) if any(v%p for v in a[i][k+1:])),None)
            if bad is None:break
            plus(k,bad,1)
    d=[abs(a[i][i]) for i in range(min(m,n)) if a[i][i]]
    assert all(x%y==0 for x,y in zip(d[1:],d))
    for row in s[len(d):]:
        assert all(sum(x*y for x,y in zip(row,col))==0 for col in zip(*M))
    return d,s

def inv(M):
    d,_=smith(M)
    return len(M[0])-len(d),[x for x in d if x>1]
def add(row,j,t):
    x=row.get(j,0)+t
    if x:row[j]=x
    else:row.pop(j,None)
def reduce(rows,keep):
    n=len(rows)
    uses=[set() for j in range(n)]
    for i,u in enumerate(rows):
        for j in u:uses[j].add(i)
    piv=[];heap=[]
    def queue(i):
        h=rows[i]
        if h and any(abs(v)==1 and j not in keep for j,v in h.items()):heapq.heappush(heap,(len(h),-i))
    for i in range(n):queue(i)
    while heap:
        length,minus=heapq.heappop(heap);i=-minus
        if rows[i] is None or len(rows[i])!=length:continue
        possible=[j for j,t in rows[i].items() if abs(t)==1 and j not in keep]
        if not possible:continue
        j=min(possible,key=lambda j:(len(uses[j]),-j))
        row=rows[i];factor=row[j]
        for y in row:uses[y].remove(i)
        ops=[]
        for k in sorted(uses[j]):
            other=rows[k];q=other[j]*factor
            ops.append((k,q))
            for y,u in row.items():
                v=other.get(y,0)-u*q
                if v:
                    if y not in other:uses[y].add(k)
                    other[y]=v
                else:
                    del other[y];uses[y].remove(k)
            queue(k)
        piv.append((i,j,row,ops));rows[i]=None
    rt=[i for i,x in enumerate(rows) if x is not None]
    ct=sorted(set(range(n))-{j for _,j,_,_ in piv})
    assert len(rt)==len(ct)<110,(n,len(rt))
    M=[[rows[i].get(j,0) for j in ct]for i in rt]
    d,S=smith(M)
    rank=len(d)
    def project(v):
        for i,j,h,ops in piv:
            if v[j]:
                t=v[j]*h[j]
                for w,a in h.items():v[w]-=a*t
        return [v[j] for j in ct]
    proj=[]
    for u in range(rank,len(rt)):
        v=[0]*n
        for i,j in enumerate(rt):v[j]=int(S[u][i])
        for i,j,h,ops in reversed(piv):v[i]=-sum(v[t]*q for t,q in ops)
        assert all(k%2 for k in v) if len(rt)-rank==1 and inv(M)[1]==[] else True
        proj.append(project(v))
    return M,ct,proj,len(piv)
def run():
 with open('regular.csv') as f,open('targets.csv') as t,open('regular_read.csv','w') as g:
    it=csv.reader(f);next(it)
    out=csv.writer(g,lineterminator='\n')
    out.writerow('case types eliminated free torsion quotient_free quotient_torsion stationary_rank'.split())
    for case in list(csv.reader(t))[1:]:
        name=case[0];k,r,z,x,c,core,w,n=map(int,case[1:]);rows=[]
        for j in range(n):
            lab,i,*kids=next(it);assert lab==name and int(i)==j
            h={j:-1}
            for v in kids:add(h,int(v),1)
            rows.append(h)
        M,ct,proj,piv=reduce(rows,{z,x,c})
        G=inv(M)
        T=inv(M+proj) if proj else G
        assert G==(r,{'cyclic':[2912],'mixed':[2]}.get(name,[])),(name,G)
        target=[0]*len(ct)
        if name=='mixed':
            target[ct.index(z)]=-2911;target[ct.index(c)]=1
        elif name=='independent':
            target[ct.index(z)]=-4593;target[ct.index(x)]=1681
        else:target[ct.index(z)]={0:0,1:-2912,2:-109552576}[k]
        ref=M+[target]
        assert inv(ref)==T and inv(ref+proj if proj else ref)==T,(name,G,T,inv(ref))
        gens=[[0]*len(ct) for _ in set((x,z,c))]
        for j,v in enumerate(sorted(set((x,z,c)))):gens[j][ct.index(v)]=1
        assert inv(M+gens)==(0,[])
        if name=='mixed':
            h=[[0]*len(ct)];h[0][ct.index(c)]=2
            assert inv(M+h)==G
        assert len(T[1])<=1
        expected={'plain':(1,[]),'independent':(1,[]),'cyclic':(0,[2912]),'infinite':(1,[2912]),'mixed':(0,[5822]),'second':(0,[109552576]),'finite':(0,[2912])}
        assert T==expected[name],(name,T)
        print('PASS physical reduction',name,n,piv,G,T,flush=True)
        out.writerow([name,n,piv,r,(G[1]or[1])[0],T[0],(T[1]or[1])[0],len(proj)])
    assert next(it,None) is None
if __name__=='__main__':run()
