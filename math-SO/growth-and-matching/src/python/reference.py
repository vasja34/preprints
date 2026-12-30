"""Independent grouping by unordered product lists on the finite grid."""
import csv,itertools as it,math
from fractions import Fraction
from pathlib import Path

def read(name):
    with (Path(__file__).resolve().parents[2] / 'tests/fixtures'/('triple_'+name+'.csv')).open(newline='') as f:
        yield from csv.DictReader(f)
def tup(v):
    return tuple(map(int,v.split()))
def prod(x,k):
    return tuple(a*b for a,b in zip(x,k,strict=True))
comparisons=list(read('counts'))
hits=iter(read('hits'))
total=0
for n in (1,2,3):
    choices=list(it.combinations(range(1,13),n))
    matches=0
    for x,ks in it.product(choices,repeat=2):
        groups={}
        for k in it.permutations(ks):
            key=tuple(sorted(prod(x,k)))
            groups.setdefault(key,[]).append(k)
        for a,b in sorted(pair for v in groups.values() for pair in it.combinations(v,2)):
            r=next(hits)
            assert n==3 and (tup(r['inputs']),tup(r['first']),tup(r['second']))==(x,a,b)
            assert (tup(r['products_first']),tup(r['products_second']))==(prod(x,a),prod(x,b))
            scale=Fraction(sum(a),sum(x))
            assert scale==Fraction(int(r['ratio_num']),int(r['ratio_den']))
            assert tuple(scale*v for v in x[1:]+x[:1])==a
            assert tuple(scale*v for v in x[-1:]+x[:-1])==b
            matches+=1
    row=(n,len(choices),len(choices),len(choices)**2*math.comb(math.factorial(n),2),matches)
    assert row==tuple(map(int,comparisons[n-1].values()))
    total+=matches
assert len(comparisons)==3 and next(hits,None) is None
rows=iter(read('assignments'))
for x in choices:
    for m in range(1,10):
        wanted=sorted(m*a*b for a,b in it.combinations(x,2))
        for k in it.permutations(m*a for a in x):
            r=next(rows)
            assert (tup(r['inputs']),int(r['multiplier']),tup(r['lengths']))==(x,m,k)
            assert tup(r['budgets'])==prod(x,k)
            assert int(r['common_budget_list'])==int(sorted(prod(x,k))==wanted)
assert next(rows,None) is None
toy=list(read('toy'))
assert len(toy)==6
for title,success in [('first',1),('second',3)]:
    part=[r for r in toy if r['assignment']==title]
    assert sorted(int(r['budget']) for r in part)==[2,3,6]
    assert sorted(int(r['length']) for r in part)==[1,2,3]
    assert sum(int(r['agrees']) for r in part)==success
    for r in part:
        x,k,y,s,t,good=map(int,list(r.values())[1:])
        assert y==x*k and s==1+(x==2) and t==1+(y==2) and good==int(s==t)
print('PASS finite switches',total,'collisions, every assigned row and both labelled triples')

import os,subprocess,tempfile
root=Path(__file__).resolve().parents[2]
fixtures=root/'tests/fixtures'
target=Path(os.environ.get('CARGO_TARGET_DIR', root/'src/rust/target')).resolve()
binary=target/'release/growth-and-matching-controls'
with tempfile.TemporaryDirectory() as tmp:
    subprocess.run([binary],check=True,cwd=tmp)
    out=Path(tmp)/'out'
    assert sorted(p.name for p in out.iterdir())==['triple_assignments.csv','triple_counts.csv','triple_hits.csv','triple_toy.csv','words.csv']
    for p in fixtures.glob('triple_*.csv'):
        assert (out/p.name).read_bytes()==p.read_bytes(),p
    with (out/'words.csv').open(newline='') as csvfile:
        data=list(csv.reader(csvfile))
    assert data[0]==['slots','budget','tuples']
    assert [tuple(map(int,r)) for r in data[1:]]==[(k,m,math.comb(k+m,k)) for k in range(13) for m in range(145)]
print('Rust and Python agree on four tables and 1885 tuple counts.')
