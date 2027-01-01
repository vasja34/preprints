"""Independent arithmetic, certificate checks, and optional byte comparisons."""
import argparse
import subprocess
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from actions import (DATA, ID, UNITS, add, check_copy, connected, mul,
                     read, relation, scale, shift, span, tables, verify)


def native(folder):
    for name, files in [("graphs", "cases coefficients switches tables polynomials"),
                        ("marked", "marked circuits recipes rules"),
                        ("components", "witnesses distinct")]:
        exe = folder/name
        with TemporaryDirectory() as tmp:
            fresh = Path(tmp)/"computed"
            subprocess.run([exe, fresh], check=True, cwd=tmp)
            assert subprocess.run([exe, fresh], cwd=tmp, capture_output=True).returncode != 0
            assert {p.stem for p in fresh.iterdir()} == set(files.split())
            for key in files.split():
                f = key+".csv"
                assert (fresh/f).read_bytes() == (DATA/f).read_bytes(), f
    for command in ["children","patterns","verify"]:
        r = subprocess.run([folder/"six",command], cwd=DATA, capture_output=True, check=True)
        if command == "verify":
            assert r.stdout.count(b"256 columns")==4
        else:
            assert r.stdout == (DATA/(command+".csv")).read_bytes()
    assert subprocess.run([folder/"six","other"], cwd=DATA, capture_output=True).returncode
    print("Native runs: 13 generated tables agree. Checked 1,024 lift columns.")


def integers(row, names):
    return tuple(int(row[name]) for name in names.split())


def sizes():
    cases = {int(r["id"]): r for r in read("cases")}
    assert len(cases) == 1494
    totals = Counter()
    for r in cases.values():
        w,b,k,s,h,m,n,u,d,c = integers(r,"w base k s h m1 m2 before_copy duplicates final_types")
        assert m == k*s and n == m*h and m>1 and h>0 and s>0
        assert u+d == c and r["status"]=="PASS"
        x,y = 1,1
        for _ in range(w):
            x,y = y,x+y
        fib = r["mode"]=="fibonacci"
        assert b == (y if fib else 2**w)
        assert (d>0) == fib
        stages = 0
        while k:
            stages += 1
            k = (k-1)//b
        assert int(r["outer_stages"])==stages
        l = int(r["inner_stages"])
        assert b**l >= s and (l==0 or b**(l-1) < s)
        totals[fib,r["targets"]] += 1
    assert totals == {(False,"three_axes"):21,(True,"three_axes"):21,
                      (False,"free_residues"):756,(True,"free_residues"):696}
    entries = set()
    for row in read("coefficients"):
        key,i,j = integers(row,"id packet root")
        entries.add((key,i,j))
        r = cases[key]
        b,k,s,h = integers(r,"base k s h")
        u = 1000*b+j-i
        assert integers(row,"plain primed") == ((k*s*(h if i else 1)-1)*u,u)
        value = (s*(h if i else 1) if i==j else 0)
        assert int(row["F0"]) == int(row["wanted0"]) == value
        for z in range(1,4):
            wanted = int(row[f"wanted{z}_mod_s"])
            if r["targets"]=="three_axes":
                assert wanted == ((s//2**z)*[0,1,-1,-1][z]*
                                  int((i,j)==[(0,0),(1,1),(0,1),(1,0)][z]))%s
            assert int(row[f"F{z}"])%s == wanted
    assert len(entries)==4*len(cases)
    graphs = tables()
    for (key, version),g in graphs.items():
        if version=="distinct":
            check_copy([r[:2] for r in graphs[key,"original"]],g)
        else:
            assert version=="original"
            r = cases[key]
            m,n = integers(r,"m1 m2")
            a = shift(relation([row[:2] for row in g],(m,n)))
            assert a[0] == (m,0,0,n)
    assert len(graphs)==21
    print("1,494 cases, 5,976 entry rows, 21 retained graphs including seven copies.")


def polynomial_checks():
    by_key = defaultdict(list)
    for r in read("polynomials"):
        key = integers(r,"id packet root")
        assert len(by_key[key]) == int(r["y_degree"])
        by_key[key].append(integers(r,"y_template_relation K y_full_relation product"))
    assert len(by_key)==56
    for rows in by_key.values():
        x,y,u,v = zip(*rows,strict=True)
        coeff = [0]*(2*len(rows)-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                coeff[i+j] += a*b
        assert tuple(coeff[:len(rows)]) == u == v and not any(coeff[len(rows):])
    for order in (1,2,3):
        a,b = Counter(), Counter()
        for r in read("switches"):
            if int(r["order"])==order:
                i,x,y,d = integers(r,"depth initial changed difference")
                assert d==y-x
                a[i],b[i] = x,y
        assert sum(a.values())==sum(b.values())==19
        from math import comb
        diff = [sum((b[i]-a[i])*(-1)**k*comb(i+k-1,k) for i in b if i>0)
                for k in range(4)]
        assert diff[:order+1] == [0]*order+[-1]
    print("56 exact products and three switch differences checked.")


def check_six():
    n = (0,-1,1,3)
    for s in (1,2,3,6):
        edges,pi = [],[]
        for r in read("children"):
            if int(r["s"])==s:
                assert len(edges)==int(r["parent"])
                edges.append(integers(r,"first second"))
                pi.append(integers(r,"u v"))
        assert pi[:4] == [(1,0),(-5,0),(0,1),(0,-5)]
        assert all(pi[i]==add(pi[x],pi[y]) for i,(x,y) in enumerate(edges))
        a = shift(relation(edges,(6,6)))
        assert a[0]==scale(6,ID)
        j = a[1]
        # Check the printed coefficient itself. Its commutant is insensitive to scalar shifts.
        scalar_part, multiplier = {1:(3,0), 2:(3,3), 3:(1,4), 6:(1,1)}[s]
        printed = add(scale(scalar_part,ID),scale(multiplier,n))
        assert tuple(x % 6 for x in j) == tuple(x % 6 for x in printed)
        tested = {v for v in product(range(6),repeat=4)
                  if all((x-y)%6==0 for x,y in zip(mul(v,j),mul(j,v),strict=True))}
        generators = [ID,n,scale(s,UNITS[0]),scale(s,UNITS[1])]
        assert tested == span(generators, (6,6)) and len(tested)==1296//(s*s)
        columns = defaultdict(list)
        for r in read("lifts"):
            if int(r["s"])==s:
                group=columns[int(r["generator"])]
                assert len(group)==int(r["parent"])
                group.append(list(map(int,r["entries"].split())))
        for g,t in enumerate(generators+list(UNITS)):
            block = columns[g]
            assert len(block)==32
            for i,col in enumerate(block):
                assert len(col)==32 and (min(col)>0 if g<4 else min(col)>=0 and max(col)<6)
                x,y = edges[i]
                err = [-(u+v) for u,v in zip(block[x],block[y],strict=True)]
                for c,(l,r) in zip(col,edges,strict=True):
                    err[l]+=c
                    err[r]+=c
                for d in range(2):
                    err.append(sum(c*p[d] for c,p in zip(col,pi,strict=True))
                               -sum(t[2*d+j]*pi[i][j] for j in range(2)))
                assert all((e==0 if g<4 else e%6==0) for e in err)
        assert (UNITS[0] in tested)==(s==1)
        print(f"Mark six, depth {s}: {len(tested)} exact residues versus 1296 modular.")


def marked():
    counts = Counter()
    for row in read("rules"):
        b,m,t,p = integers(row,"arity m torsion_order parent")
        children = tuple(map(int,row["children"].split()))
        assert p==counts[b,m,t] and len(set(children))==len(children)==b
        counts[b,m,t]+=1
    for row in read("marked"):
        key=integers(row,"arity m torsion_order")
        assert counts[key]==int(row["types"]) and key[-1]==int(row["minor_abs"])
    assert len(counts)==48
    witnesses=defaultdict(list)
    for row in read("witnesses"):
        witnesses[row["kind"]].append(integers(row,"left right"))
    for graph in witnesses.values():
        connected(graph)
    assert len(witnesses)==3
    print("48 background marked constructions and three component witnesses.")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native",type=Path,help="directory of the four compiled controls")
    opts=parser.parse_args()
    if opts.native:
        native(opts.native.resolve())
    sizes()
    polynomial_checks()
    marked()
    check_six()
    verify()
