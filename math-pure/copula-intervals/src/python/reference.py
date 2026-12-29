"""Verify the seven-row classification, repairs and constructive examples."""
import argparse
from itertools import product, permutations, combinations
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from shared import DATA, DELETIONS, PINS, native, prefix, verify_small
from construct import gate_test, check_joint, check_groups
from halves import compute
import narrow
from certificate import certificate
from construct import check_designated

SIX = ('00000211012','00110120200','01202001100','02110100020','10102002001','20020011010')


def intervals(a,b):
    n=len(a)-1
    for h in [a,b]:
        assert len(h)==n+1 and all(len(z)==n+1 for z in h)
        for i in range(n+1):
            assert h[0][i]==h[i][0]==0 and h[i][n]==h[n][i]==i
            for j in range(n):
                assert h[i][j+1]-h[i][j] in (0,1) and h[j+1][i]-h[j][i] in (0,1)
    assert all(0<=y-x<=1 for u,v in zip(a,b) for x,y in zip(u,v))
    # For a given row pair, track the largest of the four horizontal
    # deficits. Check each right endpoint against every left endpoint.
    checked=0
    for i,j in combinations(range(n+1),2):
        p,q,r,s=a[i],b[i],a[j],b[j]
        for k in range(n):
            u,v,w=q[k]-r[k],p[k]-r[k],q[k]-s[k]
            for l in range(k+1,n+1):
                assert p[l]-r[l]<=u and p[l]-s[l]<=v and q[l]-s[l]<=u and p[l]-s[l]<=w
                checked+=1
    return checked


def witness(f,k,lo,hi):
    n=len(lo)-1
    for i in range(n+1):
        assert f[i][n]==f[n][i]==i*k
        for j in range(n+1):
            assert k*lo[i][j]<=f[i][j]<=k*hi[i][j] and type(f[i][j]) is int
            if i*j:
                assert narrow.volume(f,i-1,i,j-1,j)>=0


def corners(h):
    for u,v in product([0,1],repeat=2):
        k=[row.copy() for row in h]
        k[5][2]+=1-v
        k[2][5]-=u
        for row in (k,[[2*i-a for a in line[::-1]] for i,line in enumerate(k)]):
            yield ''.join(chr(65+e) for r in row[1:7] for e in r[1:7])


def repairs(h):
    k=[row.copy() for row in h]
    k[5][2]+=1
    def failures(word):
        m=prefix(word)
        return frozenset(('+' if m[i][j]*2>k[i][j] else '-')+str(i)+str(j)
             for i,j in product(range(1,7),repeat=2) if abs(m[i][j]*2-k[i][j])>1)
    rules={frozenset([sign+site]):word for sign,site,word in
           zip('+--++----++--+',PINS,DELETIONS,strict=True)}
    rules[frozenset(('+43','-25'))]='2631574'
    rules[frozenset(('+34','-52'))]='4137526'
    assert len(rules)==16
    for rule,word in rules.items():
        assert failures(word)==rule, (word,rule,failures(word))
        m=prefix(word)
        for token in rule:
            i,j=map(int,token[1:])
            assert m[i][j]*2-k[i][j]==(2 if token[0]=='+' else -2)
    for word in permutations("1234567"):
        miss=failures(word)
        assert any(rule<=miss for rule in rules)
    return len(rules)


def visibility(compare=None):
    layers=narrow.plans()
    plans=[dict(zip(narrow.EDGES,map(int,s))) for s in SIX]
    all_weights=narrow.covers()
    assert len(all_weights)==12 and all(p in all_weights for p in plans)
    assert all(max(p[e] for p in plans)==2 for e in narrow.EDGES)
    t=[narrow.table(layers,w) for w in plans]
    a,b=narrow.envelopes(t)
    certificate(t,a,b)
    assert [a,b]==list(narrow.envelopes([narrow.table(layers,w) for w in all_weights]))
    for f in t:
        witness(f,2,a,b)
    assert intervals(a,b)==2205225
    receipt=narrow.parity(a,b)
    assert receipt==(54,684,2808,680,True)
    if compare:
        entries=native(compare/'visibility').splitlines()
        assert [list(map(int,row.split())) for row in entries]==a+b
    print("Order, free sites, empty cells, augmented rank, odd scales excluded",receipt,flush=True)


def check106(doc):
    a,b=doc['A'],doc['B']
    assert doc['m']==106 and doc['generators']==[3,5] and doc['margin']==1
    for k in (3,5):
        witness(doc[f'F{k}'],k,a,b)
    assert intervals(a,b)==doc['rectangles']==32160241
    for k,pairs in enumerate(doc['scale_pairs_1_to_60'],1):
        assert sorted(pairs)==[[x,(k-3*x)//5] for x in range(k//3+1) if (k-3*x)%5==0]
        assert bool(pairs)==(k not in (1,2,4,7))
    assert len(doc['scale_pairs_1_to_60'])==60
    assert len(doc['scale_pairs_1_to_60'][14])==2
    print("Order 106: both witnesses, 32,160,241 rectangles and 60 scale tests")


def run(compare=None):
    h=verify_small(compare)
    data=json.loads((DATA/'intervals.json').read_text())
    t=data['seven']
    assert t['twice']==h
    witness(h,2,t['A'],t['B'])
    assert intervals(t['A'],t['B'])==t['rectangles']==784
    print("Minimal repairs",repairs(h))
    p,q,total,gaps=compute()
    assert (p,q,total,len(gaps))==(37641,37641,140260714,8)
    assert gaps==sorted(corners(h))
    if compare:
        assert gaps==sorted(native(compare/'seven').splitlines())
    print("Order seven: all eight pairs agree entry by entry")
    print("Scaled additions, joint distributions and groups",gate_test(),check_joint(),check_groups())
    visibility(compare)
    print("Prescribed-reading matrix lifts",check_designated())
    check106(data['three_five'])
    print("Copula calculations passed." if not compare else "Copula calculations and full Rust comparisons passed.")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compare",type=Path,help="Directory with the release binaries")
    run(p.parse_args().compare)
