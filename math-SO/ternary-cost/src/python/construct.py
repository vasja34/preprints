"""Reference compiler. Signed lists use one-based names. Physical vertices use zero-based indices."""
from pathlib import Path
from collections import Counter,defaultdict
import csv
if not __debug__:raise SystemExit('Run with assertions')
parts={}
for line in (Path(__file__).resolve().parents[2] / 'tests/fixtures/circuits.txt').read_text().splitlines():
    key,out,*triples=line.split()
    parts[key]=([int(i) for i in out],[[int(i) for i in row] for row in triples])
def neg(u):return [-x for x in u]
def delta(xs,n):return [sum((x==j+1)-(x==-j-1) for x in xs) for j in range(n)]
def sparse(xs):
    t=Counter()
    for i in xs:t[abs(i)]+=1 if i>0 else -1
    return [i if v>0 else -i for i,v in t.items() for _ in range(abs(v))]
class Net:
    def __init__(self):
        self.table=[];self.equations=[];self.q=[];self.raw={}
    def reserve(self):
        self.table.append(None);return len(self.table)-1
    def make(self,row):
        i=self.reserve();self.table[i]=row;return i
    def part(self,key,*args):
        outputs,rules=parts[key]
        n=len(rules);base=len(self.table)
        for row in rules:self.make([base+j if j<n else args[j-n] for j in row])
        return tuple(base+i for i in outputs)
    def free(self):
        x=self.reserve()+1;self.q.append(x);return x
    def eq(self,row,d=None):
        self.equations.append((row,d))
    def strip(self,n):
        a=[self.reserve()+1 for i in range(n)]+[self.free(),self.free()]
        b=[self.free()]+[self.reserve()+1 for i in range(n)]+[self.free()]
        for i in range(n):
            self.raw[a[i]]=[a[i+1],b[i+1],b[i+2]]
            self.raw[b[i+1]]=[b[i],a[i+1],a[i+2]]
        return [a[0],a[1],b[1],b[0]],[a[n],a[n+1],b[n+1],b[n]]
    def half(self,m,z):
        # Store a coefficient using 2u-z or 2u+z and a length-one shift.
        if m<0:return neg(self.half(-m,z))
        if m==0:return []
        v=z
        for bit in bin(m//2)[2:]:
            x=self.free()
            self.eq([v,v,z if bit=='1' else -z,-x])
            v=x
        return [v] if m%2 else [v,-z]
    def target(self,name,k,r):
        z=self.free();x=self.free() if name=='independent' else z
        c=self.free() if name in ('infinite','mixed') else z
        all_in=[];all_out=[];W=[]
        if k:
            for j in range(4):
                u,y=self.strip(8*k);all_in.append(u);all_out.append(y)
                if j<3:
                    self.eq([u[0],-x]);self.eq([u[1],-z]);self.eq([u[2],-z]);self.eq([u[3],-y[0]])
            for col in zip(*all_in):self.eq(list(col),[])
            if name=='mixed':W=[[all_out[0][-1],c]]
            if name=='independent':W=[[all_out[0][-1],-z]]
        m={0:0,1:-2912,2:-109552576}[k]
        Y=[c] if name=='mixed' else self.half(m//2,z) if name=='cyclic' else []
        target=[] if Y or name=='independent' else self.half(m//2,z)*2
        while len(W)<r-int(not Y):W.append([])
        for w in W:self.eq([],w)
        assert len(self.equations)+1==len(self.q)
        C=sum(all_in+all_out,[])
        Z=sum(([a[0],a[3],b[1],b[2]] for a,b in zip(all_in,all_out)),[])
        forms=[];ds=[]
        for row,d in self.equations:
            forms.append(row)
            ds.append([z] if d is None and sum(1 if t>0 else -1 for t in row)%4 else d or [])
        forms.append(sparse(2*Y+C+neg(sum(forms,[]))))
        ds.append(sparse(Z+Y+target+neg(sum(ds,[]))))
        return (z,x,c),forms,ds
    def compile(self,forms,ds):
        count=Counter(i for row in self.raw.values() for i in row)
        slots=[j for j in self.q for _ in range(2)]+[j for j in self.raw for _ in range(3-count[j])]
        assign=defaultdict(list)
        for a,t in enumerate(slots):assign[t].append(a)
        rawdef=[t for row in self.raw.values() for t in row if t in self.q]
        rows=[[x]for x in rawdef];groups=[[i] for i in range(len(rows))]
        for f in forms:
            if not f:f=[self.q[0],-self.q[0]]
            groups.append([len(rows),len(rows)+1]);rows.extend([f[:1],f[1:]])
        n=len(slots);assert len(rows)==n
        seen=Counter(abs(x) for row in rows for x in row)
        for var,indices in assign.items():
            while seen[var]<len(indices):
                rows[-1].extend([var,-var]);seen[var]+=2
            assert (seen[var]-len(indices))%2==0,(var,indices,seen[var])
        occ=defaultdict(int)
        def take(v):
            i=occ[abs(v)];occ[abs(v)]+=1
            js=assign[abs(v)]
            return (js[min(i,len(js)-1)]+1)*(1 if v>0 else -1)
        rows=[[take(x) for x in row] for row in rows]
        M=[delta(row,n) for row in rows];J=[[0]*n for _ in rows]
        for (pair,d,q) in zip(groups[len(rawdef):],ds,self.q,strict=True):
            for v in d+[q]:J[pair[0]][assign[abs(v)][0]]+=1 if v>0 else -1
        for js in assign.values():
            bad=[j for j in js if (2*sum(r[j] for r in J)+sum(r[j] for r in M)-1)%4]
            assert len(bad)%2==0
            for j,t in zip(bad[::2],bad[1::2]):J[0][j]+=1;J[0][t]-=1
        for group in groups:
            bad=[j for j in group if (2*sum(J[j])+sum(M[j])-1)%4]
            if bad:
                assert len(bad)==2;J[bad[0]][0]+=1;J[bad[1]][0]-=1
        refs=[j-1 for j in slots]
        for inds in (range(n-1),reversed(range(n-1))):
            for i in inds:refs[i:i+2]=self.part('touch',*refs[i:i+2])
        # The first n placeholders refer to input wires after the adjustment layer.
        uses=[sum(abs(v)==j+1 for row in rows for v in row) for j in range(n)]
        copies=[];leaves=[]
        for i,k in enumerate(uses):
            lst=[(-1-i,[])]
            for _ in range(k//2):
                port,err=lst.pop(0);p=len(copies)
                g=self.part('copy',port,-1-n-p)
                copies.append((i,g))
                for a,w in zip(g,(3,1,1)):lst.append((a,err+[(w,p)]))
            assert len(lst)==k;leaves.append(lst)
        outputs=[];spare=[];sums=[];errors=[]
        for row in rows:
            terms=[];err=[]
            for v in row:
                port,chain=leaves[abs(v)-1].pop()
                if v<0:err.append((1,abs(v)-1,-1))
                for w,p in chain:err.append((w if v>0 else -w,abs(v)-1,p))
                terms.append((self.part('pass' if v>0 else 'neg',port)[0],[v]))
            while len(terms)>1:
                (a,t),(b,u),(c,w)=terms[:3];f=sparse(t+u+w)
                p=self.make([a,b,c]);spare.append(p);sums.append(f)
                for v in f:err.append((-1 if v>0 else 1,abs(v)-1,-1))
                terms[:3]=[(p,f)]
            outputs.append(terms[0][0]);errors.append(err)
        assert len(spare)==len(copies)
        for i,err in enumerate(errors):
            for a,j,p in err:
                J[i][j]-=a
                if p>=0:
                    for v in sums[p]:J[i][abs(v)-1]-=(1 if v>0 else -1)*(1 if a>0 else -1)
        assert all(not(sum(row)%2) for row in J) and all(not(sum(row)%2) for row in zip(*J))
        layer=refs+outputs
        def gate(name,*indices):
            ports=self.part(name,*(layer[i] for i in indices))
            for i,v in zip(indices,ports):layer[i]=v
        pending=Counter()
        for i in range(1,n):
            for j in range(1,n):
                if J[i][j]%2:
                    for a in (j,0):
                        gate('rect',a,n+i,n)
                        for w,v,c in [(a,n+i,2),(n+i,a,1),(n+i,n,1),(n,a,-1),(n,n,-1)]:pending[w,v]-=c
        for i,row in enumerate(J):
            for j,d in enumerate(row):pending[n+i,j]+=d
        for (i,j),a in sorted(pending.items()):
            assert a%2==0
            for _ in range(abs(a)//2):
                if i==j:gate('plus' if a>0 else 'minus',i)
                else:gate('add' if a>0 else 'sub',j,i)
        # Separate every final slot and every connection to the raw part.
        returned=iter(self.part('pass',h)[0] for h in layer[n:])
        for label,row in self.raw.items():
            self.table[label-1]=[next(returned) if j in self.q else j-1 for j in row]
        for j in self.q:self.table[j-1]=[j-1,next(returned),next(returned)]
        assert next(returned,None) is None
        resolve=layer[:n]+spare
        for i,row in enumerate(self.table):self.table[i]=[v if v>=0 else resolve[-1-v] for v in row]
        return n
def main():
    with open('regular.csv','w') as f,open('targets.csv','w') as g:
        table=csv.writer(f,lineterminator='\n');data=csv.writer(g,lineterminator='\n')
        table.writerow('case parent a b c'.split());data.writerow('case k rank z x c core ports total'.split())
        for label,k,r in [('plain',0,1),('finite',1,1),('cyclic',1,0),('infinite',1,2),('mixed',1,1),('independent',1,2),('second',2,1)]:
            b=Net();v,forms,d=b.target(label,k,r);core=len(b.table);h=b.compile(forms,d)
            data.writerow([label,k,r,*[i-1 for i in v],core,h,len(b.table)])
            for i,row in enumerate(b.table):table.writerow([label,i,*row])
            print(label,h,len(b.table))
if __name__=='__main__':main()
