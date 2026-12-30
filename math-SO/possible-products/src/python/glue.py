"""Independent finite return checks for the periodic and deletion controls."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import csv

def load(stem):
    with Path(stem+'.csv').open() as fp:
        return list(csv.DictReader(fp))

def relations(m, places, rows):
    # A path to the representative transports a bit by the XOR of its label.
    width=(m-1)//2
    part=list(range(m))
    path=[0]*m
    rules=[]
    for i,x in product(rows,range(1,width+1)):
        u,v=(places[i]-x)%m,(places[i]+x)%m
        difference=path[u]^path[v]^(1<<(i*width+x-1))
        old=part[v]
        if part[u]==old:
            rules.append(difference)
        else:
            for y in range(m):
                if part[y]==old:
                    part[y]=part[u]
                    path[y]^=difference
    return rules

def insert(base,row,value=0):
    while row:
        k=row & -row
        if k not in base:
            base[k]=(row,value)
            return True
        z,t=base[k]
        row,value=row^z,value^t
    return not value

def basis(rows):
    base={}
    for row in rows:
        assert insert(base,row)
    return base

def smallest_failure(pair_rules,whole):
    # Least-significant pivots. All nonpivots free. Choosing zero there
    # gives the least integer in each nonempty affine solution set.
    best=None
    for violation in whole:
        base=basis(pair_rules)
        if not insert(base,violation,1):
            continue
        code=0
        for pos,(bits,expected) in sorted(base.items(),reverse=True):
            if ((bits&code).bit_count()&1)!=expected:
                code|=pos
        assert not any((x&code).bit_count()%2 for x in pair_rules)
        assert (violation&code).bit_count()%2==1
        best=code if best is None else min(best,code)
    return str(best) if best is not None else '-'

def check_glue():
    data=load('glue')
    grid=[(m,(0,*q)) for m in range(4,13) for q in combinations(range(1,m),3)]
    assert len(data)==len(grid)==495
    misses=0
    for r,(m,U) in zip(data,grid,strict=True):
        assert (m,*U)==tuple(int(r[k]) for k in ['period','u','v','w','t'])
        w=(m-1)//2
        tags=range(4)
        whole=relations(m,U,tags)
        pairs=[x for a in combinations(tags,2) for x in relations(m,U,a)]
        trip={a:relations(m,U,a) for a in combinations(tags,3)}
        def count(rows):return 1<<(4*w-len(basis(rows)))
        total=count(whole)
        assert int(r['global'])==total and total*int(r['readers'])==1<<m
        assert count(pairs)==int(r['pairs'])
        assert smallest_failure(pairs,whole)==r['rival']
        misses+=r['rival']!='-'
        for i,name in enumerate('uvwt'):
            rules=(x for rows in trip if i in rows for x in trip[rows])
            assert count(rules)==int(r['anchor_'+name])==total
        assert count(sum(trip.values(),[]))==int(r['triples'])==total
        lit={k for k in range(m) if int(r['marks'])&1<<k}
        bits=[int(((u-x)%m in lit)!=((u+x)%m in lit)) for u in U for x in range(1,w+1)]
        assert sum(b<<k for k,b in enumerate(bits))==int(r['record'])
    assert misses==480
    print('PASS 495 periodic panels, every anchor projection and 480 least pair-only rivals')

def check_cuts():
    rows=load('rowcuts')
    assert Counter(int(e['h'])for e in rows)=={h:max(4,2*h)for h in range(1,21)}
    for h in range(1,21):
        R=[r for r in rows if int(r['h'])==h]
        p=8*h*h+1
        word=[5,-5,7,-1] if h==1 else [v for j in range(h)for v in (p+2*j,-p+(4*h-2)*j)]
        assert len(set(word))==len(R)==len({r['setting']for r in R})
        assert sum(int(r['bit'])for r in R)==1
        for i,(r,a,b) in enumerate(zip(R,word,word[1:]+word[:1],strict=True)):
            assert (a+b)%2==0
            assert (i,(a+b)//2,a,b,abs(a-b)//2,int(i==0))==tuple(int(r[k]) for k in ('slot','setting','start','end','input','bit'))
            q=r['omit_marks']
            assert len(q)==len(R) and set(q)<=set('01')
            truth=[int(x!=y)for x,y in zip(q,q[1:]+q[0])]
            assert [j for j,row in enumerate(R) if truth[j]!=int(row['bit'])]==[i]
        zero={x:False for x in word}
        assert all(zero[int(e['start'])]==zero[int(e['end'])] for e in R)
    print('PASS 20 finite incomplete panels and 422 actual deletion witnesses on distinct rows')

if __name__=='__main__':
    check_glue()
    check_cuts()
