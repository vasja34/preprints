"""Exact independent check of product counts and both signs."""
from itertools import product
from math import lcm
from laws import rows

def make(b):
    options={}
    queries=[]
    for raw in range(1<<(11-b)):
        m=raw<<(b-1)
        labels=[k for k in range(b,11) if m&(1<<(k-1))]
        cl={i for k in labels for i in range(b,k+1) if k%i==0}
        key=sum(1<<(i-1) for i in cl)
        queries.append((b,m,key))
        v=options.setdefault(key,(len(labels),m))
        options[key]=min(v,(len(labels),m))
    return [r+(options[r[2]][1],r[1].bit_count(),options[r[2]][0],int(options[r[2]][0]<r[1].bit_count())) for r in queries]

def check():
    allrows=sum([make(b) for b in range(1,6)],[])
    assert allrows==list(rows("targets","threshold selected spectrum maxima raw optimal wasted"))
    print("PASS targets",len(allrows),sum(e[-1] for e in allrows),"redundant raw lists")
    maxima=sorted({e[3] for e in allrows if e[0]==1})
    n=0
    for (m,d),r in zip(product(maxima,[i for i in range(-12,13) if i]),
            rows("expressions","maxima d products horner direct"),strict=True):
        mask=sum(1<<(10+i//d) for i in range(1,11) if (m>>(i-1))&1 and i%d==0)
        assert r==(m,d,m.bit_count(),mask,mask)
        n+=1
    print("PASS expressions",n,"signed runs for",len(maxima),"maximum lists")
    gap=0
    for n,r in zip(range(1,65),rows("contrast","n odd next_opposite bounded_roots free_roots common_bits"),strict=True):
        odd=set(range(1,n+1,2))
        roots=odd-{i for j in odd for i in range(1,j) if j%i==0}
        assert roots=={i for i in odd if i*3>n}
        assert {d for d in range(1,n+1) if lcm(*odd)%d==0}==odd
        assert {d for d in range(1,n+1) if any(k%d==0 for k in roots)}==odd
        assert r==(n,int(n in odd),n+1,len(roots),int(n>1),lcm(*odd).bit_length())
        gap+=int(r[3]!=r[4])
    print("PASS contrast 64 prefixes,",gap,"different prices with and without later lengths")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    check()
