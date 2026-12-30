"""Check all supports and recorded routes by independent recurrences."""
import csv,collections
def rows(n):
    with open(n+'.csv',newline='')as f:return list(csv.reader(f))[1:]
def shortest_alternate(centres,x,y,limit):
    edge={x,y}
    layer={x}
    for n in range(1,limit+1):
        layer={2*u-p for p in layer for u in centres if {p,2*u-p}!=edge}
        if y in layer:return n+1
    raise AssertionError(edge)
def displaced(centres,target,limit):
    moves={(v-u,int((v==target)^(u==target)))for u in centres for v in centres}
    layer={(0,0)}
    for n in range(1,limit//2+1):
        layer={(x+y,c^d)for x,c in layer for y,d in moves}
        if (0,1) in layer:return 2*n
    raise AssertionError(centres)
def check_return(z):
    a,b,g,r,s,p=map(int,z[:6]);word=z[6];k,d=map(int,z[-2:])
    ar,bs=a,b
    while ar!=bs:
        if ar<bs:ar+=a
        else:bs+=b
    assert (ar//a,bs//b)==(r,s) and a==s*g and b==r*g
    settings={'C':0,'V':a,'W':b}
    cs=list(settings.values())
    x=p;seen=set();odd=False
    first=settings[word[0]]
    t=a if r%2 else b
    for m in word:
        assert x not in seen;seen.add(x)
        u=settings[m];y=2*u-x
        odd^=(u==t and x%g!=0) if g>1 else (u==first and p in (x,y))
        x=y
    assert x==p and odd and k==d==len(word)
    if g>1:
        assert p%g!=0 and all(h%g==0 for h in cs)
        # Every odd fixed point is an alternating sum of centres.
        assert displaced(cs,t,k)==k==2*r
    else:
        assert shortest_alternate(cs,p,2*first-p,k)==k==(4 if r==2 else 6)
allrows=rows('returns')
assert [(int(z[0]),int(z[1]))for z in allrows]==[(a,b)for b in range(2,13)for a in range(1,b)]+[(2,2*n) for n in range(7,25)]
for z in allrows:check_return(z)
print('PASS',len(allrows),'complete witnesses, alternating displacement checks and independent shortest changed returns')
edge=collections.defaultdict(list)
for r in rows('ladders'):
    n,j,x,y,u,t,bit=map(int,r)
    assert {x,y}=={u+t,u-t} and t>0 and bit==int(j==0) and j==len(edge[n])
    edge[n].append((x,y,bit))
assert set(edge)==set(range(1,19))
total=0
for n,es in edge.items():
    p=[4+2*i for i in range(n+1)];q=[2-x for x in p]
    want=[(p[0],q[0]),(p[-1],q[-1])]+list(zip(p,q[1:]))+list(zip(q,p[1:]))
    assert [x for x,_,_ in es]==[es[i-1][1]for i in range(len(es))]
    assert len(es)==len({x for x,_,_ in es})==2*n+2
    assert {frozenset(t) for t in want}=={frozenset((x,y))for x,y,_ in es}
    assert sum(t for x,y,t in es)==1
    off={x:False for x,_,_ in es}
    assert all((off[x]^off[y])==0 for x,y,_ in es)
    total+=len(es)
seen=set()
for a,b,marks in rows('omissions'):
    n,j=int(a),int(b);es=edge[n];k=len(es)
    assert len(marks)==k and set(marks)<=set('01')
    f={e[0]:y for e,y in zip(es,marks)}
    assert [h for h,(x,y,bit)in enumerate(es)if (f[x]!=f[y])!=bool(bit)]==[j]
    seen.add((n,j))
assert len(seen)==total==len(rows('omissions'))
print('PASS 18 minimal partial conflicts,',total,'explicit single-omission readers and the constant change')
