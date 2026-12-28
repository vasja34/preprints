"""An exhaustive subset calculation, a max over budget splits and finite group checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from pathlib import Path
import os
import subprocess

# The rows encode the four requested subsets as bit masks.
REQUESTS = ((3,5,9,6),(6,10,12,3))


def polygon(key,w):
    if key not in (0,1) or len(w)!=4 or min(w)<0:
        raise ValueError("four nonnegative weights and a valid list required")
    rewards=[0]*5
    for subset in range(16):
        gain=sum(weight*(p&subset).bit_count() for p,weight in zip(REQUESTS[key],w))
        d=subset.bit_count()
        rewards[d]=max(rewards[d],gain)
    slopes=[b-a for a,b in zip(rewards,rewards[1:])]
    assert slopes==sorted(slopes,reverse=True)
    return rewards


def energy64(curve,k):
    """Return 64 times the squared-slope integral, total extra weight k/4.

    The optimizer of the budget formula can be found on the half grid. The
    augmented vertices are integer budgets. All intermediate scores use eighths.
    """
    if k<0:
        raise ValueError("the combined probe weight is nonnegative")
    # old variable j is twice the old budget
    pts=[4*(curve[j//2]+curve[(j+1)//2]) for j in range(9)]
    aug=[max(pts[j]+k*(2*s-j) for j in range(s,min(2*s,8)+1)) for s in range(9)]
    return sum((b-a)**2 for a,b in zip(aug,aug[1:]))


def scan(curve,j):
    vals=[energy64(curve,4*j+k) for k in (1,2,3)]
    n,rem=divmod(vals[0]-2*vals[1]+vals[2],4)
    assert rem==0 and 0<=n-4<=4
    return [*vals,n-4]


def contact(key):
    # A supplied weight certificate in units of one sixth.
    coeff=(12,12,24,12,36) if key==0 else (16,16,23,7,35)
    masks=REQUESTS[key]
    loads=[sum(coeff[i] for i,p in enumerate(masks) if (p>>j)&1) for j in range(4)]
    t=coeff[-1]
    x=[max(F(r),F(r+t,2)) for r in loads]
    y=[r+t-u for r,u in zip(loads,x)]
    receipt=[sum(u for j,u in enumerate(x) if (p>>j)&1) for p in masks]+[sum(y)]
    assert receipt==[78,78,78,60,126]
    total=sum(z**2 for z in x+y)
    assert total==sum(a*b for a,b in zip(coeff,receipt))
    assert total*64==energy64(polygon(key,coeff[:4]),4*t)
    return int(total)


def group_tables(k):
    # Actual permutations of a triangle or square.
    g=sorted({tuple((r+d*i)%k for i in range(k)) for d in (1,-1) for r in range(k)})
    def prod(x,y):return tuple(x[i] for i in y)
    assert k in (3,4) and len(g)==2*k
    noncommuting=sum(prod(a,b)!=prod(b,a) for a,b in product(g,repeat=2))
    assert noncommuting>0
    table=[[] for _ in range(10)]
    for u,v,w in product(g,repeat=3):
        for j,label in enumerate(((),u,v,prod(u,v),(u,v))):
            table[j].append(label)
            table[j+5].append((w,label))
    for row in table:
        assert len(set(Counter(row).values()))==1
    return noncommuting,table


def joint_common(x,y):
    """Count edges and connected components of the bipartite incidence graph."""
    edges=set(zip(x,y))
    graph={}
    for a,b in edges:
        l,r=(0,a),(1,b)
        graph.setdefault(l,set()).add(r)
        graph.setdefault(r,set()).add(l)
    count=0
    while graph:
        count+=1
        stack=[next(iter(graph))]
        while stack:
            stack.extend(graph.pop(stack.pop(),()))
    return len(edges),count


def controls():
    result=[]
    def append(kind,*values):
        result.append(kind+" "+" ".join(map(str,values)))
    for key in (0,1):
        for no,w in enumerate(product(range(5),repeat=4)):
            p=polygon(key,w)
            e=sum((b-a)**2 for a,b in zip(p,p[1:]))
            assert energy64(p,0)==64*e
            append("curve",key,no,*p,e)
            hist=[scan(p,j) for j in range(13)]
            slopes=[y-x for x,y in zip(p,p[1:])]
            for j,row in enumerate(hist):
                assert row[-1]==sum(r>j for r in slopes)
                append("gap",key,no,j,*row)
            assert [sum(row[-1]>j for row in hist) for j in range(4)]==slopes
        append("cut",key,contact(key))
    for k in (3,4):
        n,table=group_tables(k)
        for i,j in combinations_with_replacement(range(10),2):
            a,b=table[i],table[j]
            join,meet=joint_common(a,b)
            assert join*meet==len(set(a))*len(set(b))
            append("group",k,n,i,j,join,meet)
    return result


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 17612
    assert [F(contact(i),36) for i in range(2)]==[250,F(760,3)]
    print("Checked 1250 polygons, 16250 slope counts, 2 contacts and 110 group pairs.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"message-curve-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Independent slope and group computations agree on all 17612 records.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
