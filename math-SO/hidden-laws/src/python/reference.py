"""Exact checks using only the Python standard library. No output files are needed."""
import argparse
import csv
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FIX = ROOT / "tests/fixtures"
FIELD = "01 23 04 56 14 25 26"
FULL = "01 02 34 25 26 03 04"


def trans(a):
    return list(map(list, zip(*a, strict=True)))


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in trans(b)] for row in a]


def add(a, b, k=1):
    return [[x+k*y for x, y in zip(row, other, strict=True)]
            for row, other in zip(a, b, strict=True)]


def scale(a, d):
    return [[x*d for x in row] for row in a]


def eye(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


@lru_cache(maxsize=None)
def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * det(tuple(row[:j]+row[j+1:] for row in rows[1:]))
               for j, a in enumerate(rows[0]) if a)


def smith(matrix):
    previous, answer = 1, []
    for k in range(1, len(matrix)+1):
        d = 0
        blocks = list(combinations(range(len(matrix)), k))
        for rows, cols in product(blocks, repeat=2):
            d = gcd(d, det(tuple(tuple(matrix[i][j] for j in cols) for i in rows)))
        if not d:
            break
        assert d % previous == 0
        answer.append(d // previous)
        previous = d
    det.cache_clear()
    return answer


def words(row):
    return [tuple(map(int, pair)) for pair in row.split()]


def children(code):
    tab = words(code)
    return [[pair.count(i) for pair in tab] for i in range(len(tab))]


def canonical(code):
    tab = words(code)
    def renumber(p):
        names = [""] * len(p)
        for i, (a, b) in enumerate(tab):
            names[p[i]] = ''.join(map(str, sorted((p[a], p[b]))))
        return ' '.join(names)
    names = {renumber(p) for p in permutations(range(len(tab)))}
    return min(names), len(names)


def markers():
    with (FIX/"markers.csv").open() as f:
        rows = list(csv.DictReader(f))
    with (FIX/"orbits.csv").open() as f:
        cases = list(csv.DictReader(f))
    seen = set()
    for row, case in zip(rows, cases, strict=True):
        t = case["children"]
        key, size = canonical(t)
        assert key not in seen and t == row["table_code"]
        assert size == int(row["labelled_count"]) == int(case["orbit"])
        seen.add(key)
        n = int(row["n"])
        b = add(eye(n), children(t), -1)
        first, second = smith(b), smith(mul(b, b))
        assert len(first) == n-2 and first == list(map(int, row["smith_b"].split()))
        assert second == list(map(int, row["smith_square"].split()))
        free = max(first) == 1
        assert int(row["g_free"]) == free
        if free:
            assert int(row["d_free"]) == n-2-len(second)
            assert row["d_torsion"] == (' '.join(str(x) for x in second if x>1) or 'empty')
    assert len(seen) == 34
    assert sum(int(row["g_free"]) for row in rows) == 33
    assert sum(int(row["n"]) == 5 for row in rows) == 1
    print("All-minors check: 34 orbits, 33 free, 2 noncyclic finite exceptions.")
    return seen


def tables():
    for first in (True, False):
        p = children(FIELD if first else FULL)
        for i in range(7):
            group = {i}
            for _ in range(6):
                group |= {j for j in range(7) if any(p[j][k] for k in group)}
            assert len(group) == 7
        b = add(p, eye(7), -1)
        assert smith(b) == [1]*5 and smith(mul(b,b)) == [1,1,1,2,2]
        if first:
            q = [[1,0,0,0,-1,0,0],[0,0,0,0,0,1,-1]]
            k = trans(q)
            h = [2,2,2,1,2,1,1]
            u = children("05 12 23 04 46 01 14")
            n = [[1,1],[1,0]]
            assert mul(u,p) == mul(p,u) and mul(q,u) == mul(n,q)
            assert scale(u,2) == add(mul(mul(p,p),b),mul(k,mul(n,q)))
        else:
            q = [[1,0,-1,0,-1,1,0],[0,0,0,1,-1,1,-1]]
            h = [4,2,3,2,2,1,1]
            k = trans([[-s-t,-s-t,0,s,t,s,t] for s,t in [(-1,-1),(1,0)]])
            r = trans([[s+t,-s-t,0,s,t,-s,-t] for s,t in [(-1,-1),(1,0)]])
            l = [[1,-2,1,0,-1,-1,0],[0,0,0,1,-1,-1,1]]
            assert mul(p,r) == scale(r,-1) and mul(l,p) == scale(l,-1)
            for unit in eye(4):
                t = [unit[:2],unit[2:]]
                z = add(mul(k,mul(t,q)),mul(r,mul(t,l)))
                assert all(x%2 == 0 for row in z for x in row)
                lift = [[x//2 for x in row] for row in z]
                assert mul(p,lift) == mul(lift,p) and mul(q,lift) == mul(t,q)
        assert mul(p,k) == k and mul(q,p) == q and mul(q,k) == scale(eye(2),2)
        assert mul(p,trans([h])) == scale(trans([h]),2) and mul(q,trans([h])) == [[0],[0]]
    all_cases = list(product(range(2), repeat=4))
    field = [(a,b,c,d) for a,b,c,d in all_cases if b==c and (a+c+d)%2==0]
    assert len(field)==4 and (1,0,0,0) not in field
    for x,y in product(range(2),repeat=2):
        def image(mats):
            return {((a*x+b*y)%2,(c*x+d*y)%2) for a,b,c,d in mats}
        assert image(field)==image(all_cases)
    assert not any((a,d)==(1,0) and (b,c)==(0,0) for a,b,c,d in field)
    print("Both seven-type presentations, four divided lifts and all binary requests agree with the certificates.")


def signs(n):
    if n not in range(1,5):
        raise ValueError("use a dimension exponent from 1 to 4")
    q = 1<<n
    def bit(k,a,b):
        if not k:
            return 0
        h = 1<<(k-1)
        x,y = a%h,b%h
        if b<h:
            return bit(k-1,x,y) ^ int(a>=h and y!=0)
        return bit(k-1,y,x) ^ int(a>=h and y==0)
    basis, missed, total = {}, 0, 0
    for d in range(1,q):
        pairs = [a for a in range(q) if a<(a^d)]
        for a,b in product(pairs,repeat=2):
            cells = list(product((a,a^d),(b,b^d)))
            missed += sum(bit(n,x,y) for x,y in cells)%2==0
            total += 1
            row = sum(1<<(q*x+y) for x,y in cells if x and y)
            while row:
                i = row.bit_length()
                if i not in basis:
                    basis[i] = row
                    break
                row ^= basis[i]
    assert len(basis)==(q-1)**2-(q-1-n) and total==(q-1)*q*q//4
    assert missed == (168 if n==4 else 0)
    print(f"{q} labels: rank {len(basis)} of {total}, {missed} negative doubled probes.")
    return len(basis),total,missed


def compare(executables, expected):
    with tempfile.TemporaryDirectory() as work:
        lines = subprocess.check_output([executables/"hidden-laws-controls"], cwd=work, text=True).splitlines()
        assert len(lines)==34 and {canonical(t)[0] for t in lines}==expected
        subprocess.run([executables/"spectrum"], cwd=work,check=True)
        assert (Path(work)/"spectrum.csv").read_bytes()==(FIX/"spectrum.csv").read_bytes()
    print("Rust orbits match the independent labelled list. The local grid matches its regression fixture.")


def grid():
    with (FIX/"spectrum.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==24
    assert [sum(int(row[key]) for row in rows) for key in
            ["rings","positive_rings","unary_families","no","yes","both"]]==[3243,1815,2367,591,1766,10]
    for row in rows:
        p,a,c = (int(row[k]) for k in ("p","a","c"))
        count = sum(p**(2*i+j) for b in range(a+1) for i in range(b+1) for j in range(b+1-i))
        assert int(row["rings"])==count
        if (p,a,c)==(5,1,1):
            assert count==32 and int(row["positive_rings"])==26 and int(row["both"])==1
    for s in (1,2,3,6):
        rings=[(x,y,z,w) for x,y,z,w in product(range(6),repeat=4)
               if (y+z)%s==0 and (w-x-3*z)%s==0]
        assert len(rings)==1296//(s*s)
    turn=[[2,1],[-5,-2]]
    assert mul(turn,turn)==scale(eye(2),-1)
    assert not any((x*x+5*y*z+1)%25==0 and 2*x%5==0 and (y-z)%5==0
                   for x,y,z in product(range(25),range(25),range(5)))
    print("24 local rows, 3243 rings, 2367 families, periods (5,25) and all four rings at six checked.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native",type=Path)
    args=parser.parse_args()
    tables()
    expected=markers()
    grid()
    for exponent in range(1,5):
        signs(exponent)
    if args.native:
        compare(args.native.resolve(),expected)
