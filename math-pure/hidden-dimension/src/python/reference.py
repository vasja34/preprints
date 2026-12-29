"""Reconstruct the finite claims from the packaged data with exact arithmetic."""
from pathlib import Path
import argparse
import json
import subprocess
import sys
from itertools import combinations
from math import gcd, lcm

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from shared import DATA, native, verify_small
from factor import construct, export


def costs():
    """Use only the two capacity inequalities. Rust grows actual trees."""
    def weak(s, k):
        if k==1:
            yield (s,)
            return
        for x in range(s+1):
            for row in weak(s-x,k-1):
                yield (x,*row)
    results={}
    for size in range(1,11):
        for m in weak(size,6):
            _,x,y,b,z,c=m
            if x>b+2*z or y+z>c:
                continue
            results[m]=4*max(0,x-b-z)
    return results


def rank_check(data):
    """The pins are in unscaled units, the witness cells in units of 1/Q."""
    r,c,q=data['R'],data['C'],data['Q']
    total=data['M']
    assert data['n']==r+c and data['D']==4*total
    assert sum(data['rows'])==sum(data['cols'])==total
    assert data['rows'][-1]==data['cols'][-1]==1
    x={(i,j):v for i,j,v in data['x']}
    pins={(i,j):v for i,j,v in data['obs']}
    assert len(x)==len(data['x']) and len(pins)==len(data['obs'])
    assert all(1<=i<=r and 1<=j<=c and v>0 for (i,j),v in x.items())
    prefix=[[0]*(c+1) for _ in range(r+1)]
    unknown={}
    denominator=1
    for i in range(1,r+1):
        for j in range(1,c+1):
            p=x.get((i,j),0)+prefix[i-1][j]+prefix[i][j-1]-prefix[i-1][j-1]
            prefix[i][j]=p
            denominator=lcm(denominator,q//gcd(q,p))
            if (i,j) in pins:
                assert p==q*pins[i,j]
            else:
                assert i<r and j<c
                unknown[i,j]=1<<len(unknown)
    assert [prefix[i][c]-prefix[i-1][c] for i in range(1,r+1)]==[q*v for v in data['rows']]
    assert [prefix[r][j]-prefix[r][j-1] for j in range(1,c+1)]==[q*v for v in data['cols']]
    assert denominator==q and prefix[2][4]%q==1
    pivots={}
    for i,j,a,b in data['rectangles']:
        assert 0<=i<i+a<=r and 0<=j<j+b<=c
        assert all((s,t) in pins or not s or not t for s in (i,i+a) for t in (j,j+b))
        assert prefix[i][j]+prefix[i+a][j+b]==prefix[i][j+b]+prefix[i+a][j]
        for s in range(i+1,i+a+1):
            for t in range(j+1,j+b+1):
                v=unknown.get((s,t),0)^unknown.get((s-1,t),0)^unknown.get((s,t-1),0)^unknown.get((s-1,t-1),0)
                while v:
                    bit=v.bit_length()-1
                    if bit not in pivots:
                        pivots[bit]=v
                        break
                    v^=pivots[bit]
    assert len(pivots)==len(unknown)
    return len(data['rectangles']),len(unknown),len(pivots),4*total,4*total*denominator


def execute(name,*args):
    result=subprocess.run([sys.executable,'-IB',str(HERE/name),*map(str,args)],
                          text=True,check=True,stdout=subprocess.PIPE)
    lines=result.stdout.splitlines()
    print(Path(name).name,len(lines),"lines",lines[-1][:110],flush=True)
    return result.stdout


def run(compare=None):
    verify_small(compare)
    answers=costs()
    assert len(answers)==2141
    if compare:
        actual=[tuple(map(int,line.split())) for line in native(compare/'forests').splitlines()]
        assert actual==[(*m,v) for m,v in sorted(answers.items())]
    print("Three-level feasible inputs through ten nodes",len(answers))
    for q,expected in [(13,(25,272,272,240,3120)),(997,(99,950,950,700,697900))]:
        received=json.loads((DATA/f'factor-{q}.json').read_text())
        made=json.loads(json.dumps(export(construct(q))))
        assert made==received
        receipt=rank_check(received)
        assert receipt==expected
        print(q,"rectangles, unknowns, rank, denominator and least dimension",*receipt)
    execute("fields.py")
    execute("universal.py")
    doc=json.loads(execute("universal.py","example"))
    assert doc==json.loads((DATA/"monoid.json").read_text()) and doc["denominator"]==3112
    execute("tail.py")
    execute("sparse.py")
    execute("stability.py")
    execute("grid.py")
    execute("../notes/check_cutoffs.py",14)
    execute("../notes/probes/check.py",512)
    print("Flag calculations passed." if not compare else "Flag calculations and full Rust comparisons passed.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compare",type=Path,help="Directory with the release binaries")
    run(p.parse_args().compare)
