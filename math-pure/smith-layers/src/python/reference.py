"""Independent exact lattice and minor checks using the Python standard library."""
import csv
from itertools import combinations
from math import comb, gcd, prod
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / 'tests/data'
if not __debug__:
    raise RuntimeError("Run without -O")


def table(name):
    with (DATA / (name + '.csv')).open() as stream:
        yield from csv.DictReader(stream)


def columns(r, statistic=None):
    c = [comb(2*r-d-1, r-1) for d in range(r)]
    for d in range(1, r):
        for j in range(d):
            m, b = comb(2*r-j, d-j), comb(r-j, d-j)
            x, y = (0, b) if j else (b, 0)
            v = [x, m-y, m*c[d]-y*c[j]]
            if statistic is not None:
                v.append(m*statistic(d)-y*statistic(j))
            yield v


def triangular(vectors, dimension):
    # Incremental column basis. Quotient and exchange preserve the exact
    # embedded lattice. There is no bound on intermediate integer sizes.
    basis = [None]*dimension
    for v in vectors:
        for i in range(dimension):
            while v[i]:
                if basis[i] is None:
                    basis[i] = v if v[i] > 0 else [-a for a in v]
                    v = [0]*dimension
                    break
                w = basis[i]
                q = v[i] // w[i]
                v = [a-q*b for a,b in zip(v,w)]
                if v[i]:
                    basis[i], v = v, w
    return [v for v in basis if v is not None]


def det(cols):
    if not cols:
        return 1
    return sum((-1)**j * col[0] * det([v[1:] for v in cols[:j]+cols[j+1:]])
               for j, col in enumerate(cols))


def factors(cols):
    result = []
    prev = 1
    for order in range(1, min(len(cols),len(cols[0]))+1):
        div = gcd(*(det([[c[i] for i in rows] for c in block])
                    for rows in combinations(range(len(cols[0])),order)
                    for block in combinations(cols,order)))
        if div == 0:
            break
        assert div % prev == 0
        result.append(div // prev)
        prev = div
    return result


def core():
    records = list(table('core'))
    assert len(records)==127
    for r,row in enumerate(records,2):
        basis = triangular(columns(r),3)
        s = factors(basis)
        g = gcd(*(comb(r,k) for k in range(1,r)))
        b = gcd(*(comb(r,k) for k in range(2,r-1)))
        eps = 2 if (r-1) & (r-2) == 0 else 1
        if r>=4:
            assert s == [g,g,g*eps]
            assert all(x%g==y%g==(z-y)%(g*eps)==0 for x,y,z in basis)
        low = sum(comb(2*r,d) for d in range(1,r))
        step = low+comb(2*r,r)+2
        rank = low+comb(2*r,r-1)-1+len(s)
        expected = [r,comb(r,2),g,b,len(s),*s,*([0]*(3-len(s))),prod(s),
                    2**(2*r+1),step,rank,step-rank]
        assert list(map(int,row.values()))==expected, (r,s)
    print('127 unrestricted integer column lattices and size records agree')


def examples():
    for t in (1,3,9,27,81):
        cols = list(columns(5,lambda d:1+t*comb(d,2)))
        assert factors(cols)==[1,5,5,90*t]
    s = list(columns(5,lambda d:comb(d,2)))
    assert factors(s)==[1,5,5,90]
    cuts = [[1,0,0],[0,1,0],[0,0,1],[-1]*3,[1,1,0],[1,0,1],[0,1,1]]
    choices = [(0,0),(1,0),(0,1),(1,1),(1,-1)]
    matrix = [[a*x for a in choices[(58249//5**i)%5] for x in v] for i,v in enumerate(cuts)]
    assert factors(matrix)==[1,1,1,2,2,4]
    assert [sum(min(k,e) for e in (1,1,2)) for k in range(4)]==[0,3,4,4]
    print('Signed sample and six complete four-row minor computations agree')


def profiles():
    for a in range(9):
        for b in range(9):
            for n in range(11):
                gains=sum(int(i>=min(a,b))-int(i>=b) for i in range(n))
                assert gains==min(n,b)-min(n,a,b)
    for row in table('pins'):
        r=int(row['weight'])
        free = {1:4,2:4,3:6}[r]
        qs = [] if row['side']=='primal' else {1:[],2:[2],3:[3,3]}[r]
        m=int(row['target'])
        assert int(row['ratio'])==m**free*prod(gcd(q,m) for q in qs)
    print('891 directed comparisons and 24 pin predictions agree')


def marked():
    # Projected integer map for the horizontal mark and a graph.
    # Compute determinantal divisors independently of the depth formula.
    tests=0
    for p in (2,3,5):
        for k in range(1,7):
            for q in (0,1,p,p**2,p**4,-p**3,1+p):
                diag=factors([[1,0,0,0],[1,p**k,q,q*p**k]])
                assert diag==[1,gcd(q,p**k)]
                assert diag[-1]==gcd(diag[-1],p**k)
                for n in range(8):
                    v=sum(1 for i in range(1,k+1) if q%(p**i)==0)
                    assert gcd(diag[-1],p**n)==p**min(n,k,v)
                tests+=1
    # The two common coordinates give the extra map [1 1].
    assert factors([[1,0,0,0,0],[1,27,0,0,0],[0,0,0,0,1],[0,0,0,0,1]])==[1,1,27]
    # Retain all 639 source positions, including zeros, in the stacked map.
    for k in range(1,13):
        for n in range(15):
            for p,b in ((2,1),(5,3)):
                qs=[1]*594+[5,5,10]+[0]*42
                val=prod(gcd(q,10**k,p**n) for q in qs)
                assert val==p**(42*min(k,n)+b*(n>0))
                bound=prod(gcd(q,p**n) for q in qs)
                assert bound==p**(42*n+b*(n>0))
                assert val<=bound and (val==bound)==(k>=n)
    print(tests,'graph matrices by minors, common coordinate and 360 stacked profiles agree')


if __name__=='__main__':
    core()
    examples()
    profiles()
    marked()
