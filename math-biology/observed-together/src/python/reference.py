"""Counting, reconstruction and independent rational checks, using only Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

BASES = "TCAG"
WORDS = tuple(map("".join,product(BASES,repeat=3)))
SETS = [(),(0,),(1,),(2,),(0,1),(1,2),(2,0),(0,1,2)]
ROOT = Path(__file__).resolve().parent
DIGEST = "7bb666c43bf5968a38995ee3120c0b03177a0ca758bd76c4963b3aa80d7386e1"

def check(ok, *detail):
    if not ok:
        raise ValueError(detail)

def rows():
    raw = (ROOT / "tables.tsv").read_bytes()
    check(sha256(raw).hexdigest() == DIGEST,"table bytes")
    d = {int(j):s for j,s in (line.split() for line in raw.decode().splitlines()[1:])}
    check(len(d)==27 and len(set(d.values()))==25, "row count")
    return d

def histories(code):
    book = dict(zip(WORDS,code,strict=True))
    return tuple("".join(book[x[k:]+x[:k]] for k in range(3)) for x in WORDS)

def key(t,i):
    return t[i]+t[(i+1)%3]

def panels(choice):
    picked = set(choice)
    check(len(picked)==len(choice) and all(type(x) is int and 0<=x<=2 for x in choice),
          "choose distinct starts from 0, 1, 2")
    return [s for s in SETS if set(s)==picked][0]

def project(h,counts,choice):
    """Use one common population. Hidden counts occur only on the forward path."""
    check(len(counts)==64 and all(type(n) is int and n>=0 for n in counts),"bad counts")
    out={i:Counter() for i in range(3)}
    out.update({3+i:Counter() for i in panels(choice)})
    for t,n in zip(h,counts,strict=True):
        if n:
            for i in out:
                out[i][t[i] if i<3 else key(t,i-3)] += n
    return out

def graph(h,picked):
    i=picked[0]
    return [((3+i,key(t,i)), ((i+2)%3,t[(i+2)%3]) if len(picked)==1
             else (3+(i+1)%3,key(t,(i+1)%3))) for t in h]

def order(edges):
    """Prefer the least address eligible on either side, keeping distinct edges."""
    adj=defaultdict(set)
    for j,pair in enumerate(edges):
        for v in pair:
            adj[v].add(j)
    left=set(range(len(edges)))
    ans=[]
    while left:
        item=next(((j,u,v) for j in sorted(left) for u,v in
                   (edges[j],edges[j][::-1]) if len(adj[u])==1),None)
        if item is None:
            # Walk until a vertex repeats, preserving edge identities.
            v=edges[min(left)][0]
            seen,walk={},[]
            while v not in seen:
                seen[v]=len(walk)
                j=min(adj[v]-set(walk[-1:]))
                walk.append(j)
                a,b=edges[j]
                v=b if v==a else a
            cycle=walk[seen[v]:]
            return ans,(cycle[::2],cycle[1::2])
        j,u,v=item
        ans.append(item)
        adj[u].remove(j)
        adj[v].remove(j)
        left.remove(j)
    return ans,None

class AmbiguousDesign(ValueError):
    """The map fails somewhere. The submitted report may still be unique."""

def decode(code,choice,record):
    """Only the code, named panel choices and released histograms are inputs.
    Keys 0,1,2 denote singles. Key 3+i denotes the ordered pair at start i.
    A sparse dictionary omits zero bins. Return the 64 counts and leaf trace.
    """
    h=histories(code)
    s=panels(choice)
    possible=project(h,[1]*64,s)
    check(isinstance(record,dict) and set(record)==set(possible)
          and all(type(k) is int for k in record),"wrong histograms")
    obs={}
    for i,v in record.items():
        check(isinstance(v,dict),"bad histogram")
        check(all(type(n) is int and n>=0 and a in possible[i] for a,n in v.items()),
              "inadmissible count or label")
        obs[i]=Counter(v)
    check(len({sum(v.values()) for v in obs.values()})==1,"unequal totals")
    for i in s:
        for k in [0,1]:
            test=Counter()
            for label,num in obs[3+i].items():
                test[label[k]]+=num
            check(test==obs[(i+k)%3],"inconsistent projection")
    if not s:
        raise AmbiguousDesign([0,5,17,20],[1,4,16,21])
    path,cycle=order(graph(h,s))
    if cycle:
        raise AmbiguousDesign(*cycle)
    w=[0]*64
    residual={i:d.copy() for i,d in obs.items()}
    trace=[]
    for j,(i,x),(k,y) in path:
        n=residual[i][x]
        before=residual[k][y]
        check(before>=n,"negative residual",WORDS[j],x,n,y,before)
        residual[i][x]=0
        residual[k][y]-=n
        w[j]=n
        trace.append((WORDS[j],x,n,y,before,before-n))
    used={a for _,u,v in path for a,_ in (u,v)}
    check(all(not any(residual[i].values()) for i in used),"nonzero residual")
    check(project(h,w,s)==obs,"final report discrepancy")
    return w,trace

def population(bag):
    c=Counter(bag)
    return [c[i] for i in range(64)]

def example(I=1,T=2,A=2):
    return {0:{"L":6,"R":2},1:{"Y":3,"C":3,"G":2},
            2:{"I":I,"T":T,"A":A,"V":2,"E":1},3:{"LY":3,"LC":3,"RG":2}}


def rank(code, selected):
    # Separate exact rational incidence calculation. No graph or leaf operations.
    pivots = {}
    for j in range(64):
        r = [code[j], code[4*(j%16)+j//16], code[16*(j%4)+j//4]]
        col = {(i,r[i]):Fraction(1) for i in range(3)}
        for i in selected:
            col[i+3,r[i],r[(i+1)%3]] = Fraction(1)
        while col:
            u = min(col)
            if u not in pivots:
                pivots[u] = {a:b/col[u] for a,b in col.items()}
                break
            t = col[u]
            for a,b in pivots[u].items():
                c = col.get(a,0)-b*t
                if c:
                    col[a] = c
                else:
                    col.pop(a,None)
    return len(pivots)

def image_at_three(h):
    # Each byte represents a sorted list element in a column. Sorting repeats is essential.
    def signature(t):
        return tuple("".join(sorted(u)) for u in zip(*t))
    return len({signature(t) for t in combinations_with_replacement(h, 3)})

def census():
    for j,code in rows().items():
        h=histories(code)
        check(len(set(h))==64,j,"individual")
        ranks=[rank(code,s) for s in SETS]
        check([r==64 for r in ranks]==[len(s)>=(2 if j in (6,15,27,28) else 1)
                                          for s in SETS],"rank",j)
        for s,r in zip(SETS,ranks):
            weights=[(i*i+3*i+j)%17 for i in range(64)]
            try:
                w,_=decode(code,s,project(h,weights,s))
                check(r==64 and w==weights,"decoder",j,s)
            except AmbiguousDesign as e:
                a,b=map(population,e.args)
                check(r<64 and a!=b and project(h,a,s)==project(h,b,s),"exchange",j,s)
        keys=image_at_three(h)
        check((keys==comb(66,3))==(j not in (6,15,27,28)),j,"mass three")
        yield [j,*ranks,keys]

def main():
    result="id,none,p0,p1,p2,p01,p12,p20,all,mass3\n"
    result+="".join(",".join(map(str,line))+"\n" for line in census())
    if sys.argv[1:]==["--csv"]:
        print(result,end="")
        return
    check(len(sys.argv)==1,"use no argument or --csv")
    check(result.encode()==(ROOT/"counts.csv").read_bytes(),"counts.csv")
    w,trace=decode(rows()[1],(0,),example())
    check(w==population([2,3,3,18,18,19,31,47]),"worked example")
    for word,x,n,y,old,new in trace:
        if n:
            print(f"{word} takes {n} at {x}. {y} changes from {old} to {new}.")
    print("PASS 27 rows, 216 rational ranks, designs and exchanges, mass-three census, eight copies.")

if __name__=="__main__":
    main()

