"""Independent check. Switch one structural class at a time in the external chart."""
import csv,itertools,collections
def spelling(x):return 'A'*x or 'B'*(-x) or 'C'
def patterns(d,u,v,w):
    incident=collections.Counter()
    for k,(z,x) in enumerate(itertools.product((u,v,w),(1,2))):
        for a in (z+d*x,z-d*x):incident[a]|=1<<(5-k)
    records={0}
    for word in incident.values():records |= {key^word for key in records}
    return records
if not __debug__:raise SystemExit('Use assertions')
reference=patterns(1,0,1,2)
totals=collections.Counter()
with open('devices.csv',newline='') as f:
    grid=range(-3,4)
    cases=((d,u,v,w) for d in grid if d for u,v,w in itertools.permutations(grid,3))
    for row,case in zip(csv.DictReader(f),cases,strict=True):
        d,u,v,w=case
        assert [row[k] for k in 'duvw']==list(map(spelling,case))
        values=patterns(*case)
        bad=[n for n in values if sum(map(int,(f'{n:06b}'[i] for i in (0,3,4))))%2==1]
        assert row['obstruction']==(f'{min(bad):06b}' if bad else '')
        assert len(values)==int(row['patterns'])
        assert (values==reference)==bool(int(row['same']))==(not bad)==bool(int(row['even']))==(w-v==v-u and abs(v-u)==abs(d))
        near=[abs(v-u)==1,abs(w-v)==1,abs(w-u)==1]
        assert [int(row[k]) for k in ('uv','vw','uw','unital')]==near+[abs(d)==1]
        if values==reference:assert near==[abs(d)==1,abs(d)==1,False]
        totals[values==reference,abs(d)==1]+=1
assert sum(totals.values())==1260 and totals[True,True]==20 and totals[True,False]==16
print('PASS independent device comparison, 20 unital and 16 nonunital matches, 1224 failures')
