"""Three-slot signatures and independent finite forests."""
from itertools import combinations,permutations
from collections import defaultdict
from functools import lru_cache
import csv
def val(x):
    assert x=='C' or set(x) in [{'A'},{'B'}]
    return x.count('A')-x.count('B')
def read(s):
    with open(s+'.csv',newline='')as f:return list(csv.DictReader(f))
def forest(d,s):
    tree=defaultdict(dict);masks=[]
    for j,u in enumerate(s):
        for x in range(1,6):
            a,b=u+x*d,u-x*d
            bit=1<<(5*j+x-1)
            stack=[(a,0)];seen={a}
            while stack:
                z,v=stack.pop()
                if z==b:
                    masks.append(v|bit);break
                for y,r in tree[z].items():
                    if y not in seen:stack.append((y,r|v));seen.add(y)
            else:tree[a][b]=tree[b][a]=bit
    return masks
def signature(d,s):
    triples=[]
    for i,j,k in combinations(range(len(s)),3):
        a,b,c=s[i],s[j],s[k]
        if (a-b)%d==0 and (a-c)%d==0:
            triples.append((i,j,k,abs((b-c)//d),abs((a-c)//d),abs((a-b)//d)))
    return len(s),tuple(triples)
@lru_cache(None)
def partitions(xx):
    if not xx:return ((),)
    a,*rest=xx
    groups=[((a,),*t) for t in partitions(tuple(rest))]
    for b in rest:
        groups.extend(((a,b),*t) for t in partitions(tuple(i for i in rest if i!=b)))
    return tuple(groups)
def blocks(key):
    n,trips=key
    covers=set(frozenset(z[:3]) for z in trips)
    parts=[]
    while covers:
        a=covers.pop()
        while True:
            b=next((g for g in covers if g&a),None)
            if b is None:break
            a=a|b;covers.remove(b)
        parts.append(tuple(sorted(a)))
    free=tuple(i for i in range(n)if all(i not in p for p in parts))
    return sorted(parts),free
data=read('panels')
fam=defaultdict(list);inv={};idx={};allcases=set()
for line,t in enumerate(data,1):
    d=val(t['d']);s=() if t['settings']=='-' else tuple(map(val,t['settings'].split('.')))
    assert int(t['panel'])==line
    allcases.add((d,s))
    g=int(t['family'])
    key=signature(d,s)
    assert inv.setdefault(key,g)==g
    eq=forest(d,s)
    assert ('.'.join(map(str,eq))or '-')==t['equations']
    assert int(t['free_slots'])==5*len(s)-len(eq)
    assert idx.setdefault((len(s),tuple(eq)),g)==g
    if fam[g]:assert fam[g][0][3]==key and fam[g][0][4]==eq
    fam[g].append((line,d,s,key,eq))
assert allcases=={(d,s) for k in range(7)for s in permutations(range(6),k)for d in range(-4,5)if d}
assert len(data)==len(allcases)==15656
profiles=read('profiles')
assert len(profiles)==len(idx)==len(inv)==len(fam)
for number,r in enumerate(profiles,1):
    g=int(r['family'])
    group=fam[g]
    i,d,s,key,eq=group[0]
    vis,loose=blocks(key)
    extra=min(partitions(loose),key=len)
    n=max(1,len(vis)+len(extra))
    assert (g,i,len(group),len(vis),len(loose),n)==(number,*map(int,[r[k] for k in ['example','members','visible','loose','minimum']]))
    assert r['lengths']==''.join('+' if t>=n else '-' for t in range(1,5))
    for dd in range(n,5):
        for z in (dd,-dd):
            rset=[None]*len(s)
            for j,box in enumerate(vis+list(extra)):
                for l,p in enumerate(box):
                    rset[p]=j+z*((s[p]-s[box[0]])//d if len(box)>2 else l)
            assert len(set(rset))==len(s) and signature(z,rset)==key and forest(z,rset)==eq
print('PASS',len(data),'panels,',len(profiles),'record families, independent path equations, triple signatures and packing checks')
