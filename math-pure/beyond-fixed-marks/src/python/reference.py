"""Independent integer calculations for the finite control tables.

Regenerate with Python, read the stored fixtures, and compare the Rust output.
The endpoint schedules and directed lengths are tested separately.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import os
import subprocess
from itertools import combinations, product
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
from typing import Iterator

ROOT = Path(__file__).resolve().parents[2]
MATRIX_PRIMES = (2, 3, 5, 7)
PLACES = (2, 3, 5, 7, 11)
Row = tuple[int, ...]


def powers() -> Iterator[Row]:
    for p in (*PLACES, 13):
        r = 1
        while (m := p ** r) <= 32768:
            for n in range(-128, 129):
                # Count exactly the first r exponents that divide n.
                size = p ** sum(n % p**i == 0 for i in range(1, r + 1))
                if gcd(m, n) != size:
                    raise ArithmeticError((p, r, n))
                yield p, r, n, m, size, size
            r += 1


def subgroups(m: int) -> dict[int, frozenset[tuple[int, int]]]:
    """Start with zero and adjoin a new point until the whole lattice is reached."""
    if not 2 <= m <= 8:
        raise ValueError("expected a modulus between 2 and 8")
    todo = [frozenset({(0, 0)})]
    seen = set(todo)
    ambient = set(product(range(m), repeat=2))
    while todo:
        group = todo.pop()
        for a, b in ambient - group:
            extension = frozenset(
                ((x + a*j) % m, (y + b*j) % m) for x, y in group for j in range(m)
            )
            if extension not in seen:
                seen.add(extension)
                todo.append(extension)
    return {sum(1 << (m*y+x) for x, y in group): group for group in seen}


def rows() -> Iterator[Row]:
    for m in (2, 3, 4, 5, 7, 8):
        for mask, group in sorted(subgroups(m).items()):
            for a, b in product(range(m), repeat=2):
                g = gcd(m, *(a*x+b*y for x, y in group))
                fibre = len(group)*g // m
                for d in range(1, m+1):
                    if m % d:
                        continue
                    join = m // gcd(g, d)
                    cut = sum((a*x+b*y) % d == 0 for x, y in group)
                    if join*cut != len(group)*(m//d):
                        raise ArithmeticError((m, mask, a, b, d))
                    yield m, mask, a, b, d, m//g, fibre, join, cut


def matrices() -> Iterator[Row]:
    for p in MATRIX_PRIMES:
        for a, b, c, d in product(range(p), repeat=4):
            rank = 2 if (a*d-b*c) % p else int(any((a, b, c, d)))
            for line in range(-1, p+2):
                if line == -1:
                    constraint = rank
                elif line == p+1:
                    constraint = 0
                elif line == p:
                    constraint = int(bool(a or b))
                else:
                    constraint = int(bool((c-line*a) % p or (d-line*b) % p))
                yield (p, a, b, c, d, line, p**rank, p**(2-rank), p**(rank-constraint),
                       p**(2-constraint), p**(4-2*constraint))


def scalar() -> Iterator[Row]:
    for p, k, n in product(MATRIX_PRIMES, range(1, 5), range(-30, 31)):
        m = p**k
        g = gcd(m, n)
        yield p, k, n, m, g, m//g, g


def flags() -> Iterator[Row]:
    for p in PLACES:
        samples = [r[::-1] for r in product((-1, 0, 1), repeat=6)]
        samples += [(1, 1, 1, -1, 0, 2), (p, 0, 0, 1, 1, p)]
        for code, row in enumerate(samples):
            def rank(k: int) -> int:
                pairs = list(zip(row[:2*k:2], row[1:2*k:2]))
                if any((a*d-b*c) % p for (a, b), (c, d) in combinations(pairs, 2)):
                    return 2
                return int(any(x % p for x in row[:2*k]))
            dims = [rank(i) for i in range(4)]
            jumps = [b-a for a, b in zip(dims, dims[1:])]
            if not set(jumps) <= {0, 1} or sum(jumps) != dims[-1]:
                raise ArithmeticError(row)
            yield p, code, *row, *jumps, dims[-1], p**(2-dims[-1])


def parameters() -> Iterator[Row]:
    for p, n, t in product(PLACES, range(1, 5), range(-12, 13)):
        yield p, 3 if p == 2 else 2, n, t


def cyclic() -> Iterator[Row]:
    for p, q, n, t in parameters():
        v = sum(t % p**j == 0 for j in range(1, n+1))
        yield p, q, n, t, v, v, int(t % q == 0), int(t % q == 0)


def identity() -> Iterator[Row]:
    for p, _, n, t in parameters():
        v = sum(t % p**j == 0 for j in range(1, n+1))
        for a, b in product(range(n+1), repeat=2):
            result = max(0, b-a-v)
            yield p, n, t, a, b, result, result


def support() -> Iterator[Row]:
    for p, q, n, t in parameters():
        yield p, q, n, t, p**n*q//gcd(t, p**n*q), p**n//gcd(t, p**n), int(gcd(t, p*q) > 1)


def grids() -> Iterator[Row]:
    """Count failures by choices per block. Rust enumerates the whole grid."""
    for q in range(2, 7):
        for a, n, m in product(range(q+1), range(1, 5), range(5)):
            total = q ** (m*n)
            if total <= 20000:
                yield q, a, n, m, total, (q**n - a**n)**m


def lengths() -> Iterator[Row]:
    """Depth t means the image of the ideal generated by p**t."""
    for p, n in product((2, 3, 5), range(5)):
        for a, b, t in product(range(n+1), repeat=3):
            xt, yt = max(0, t-a), max(0, t-b)
            delta, answer = max(0, xt-yt), max(0, b-a)
            yield p, n, a, b, t, xt, yt, delta, answer-delta, abs(t-b), answer


def truncated(p: int, x: int, k: int) -> int:
    return sum(x % (p**i) == 0 for i in range(1, k+1))


def normal(p: int, a: int, b: int, c: int, d: int, k: int) -> tuple[int, int]:
    """Valuations of the determinantal divisors, truncated at the requested precision."""
    u = min(truncated(p, x, k) for x in (a, b, c, d))
    v = truncated(p, a*d-b*c, u+k)-u
    if not 0 <= u <= v <= k:
        raise ArithmeticError((a, b, c, d, u, v))
    return u, v


def depth() -> Iterator[Row]:
    for p in (2, 3, 5):
        for a, b, c, d in product(range(-3, 4), repeat=4):
            u, v = normal(p, a, b, c, d, 3)
            yield p, a, b, c, d, *(int(u<=i)+int(v<=i) for i in range(3)), 6-u-v


def interval() -> Iterator[Row]:
    for p in MATRIX_PRIMES:
        matrices = [t[::-1] for t in product(range(p), repeat=4)]
        matrices.extend([(1,0,0,p), (p,0,0,p), (p*p,0,0,p*p), (1,p,0,0)])
        for a, b, c, d in matrices:
            for k in range(-3, p+2):
                if k == -3:
                    src, factors = 0, ()
                elif k == -2:
                    src, factors = 2, normal(p,a,b,c,d,2)
                else:
                    x, y = (1,0) if k == -1 else (0 if k==p+1 else k, 1)
                    v = gcd(a*x+b*y, c*x+d*y)
                    src, factors = 1, (truncated(p, v, 2),)
                rank = factors.count(0)
                length = sum(2-w for w in factors)
                yield (p,k,a,b,c,d,src,rank,rank,2-rank,src-rank,
                       p**length,p**(length-rank),p**(rank+2))


def extension() -> Iterator[Row]:
    """Nonzero labels 1,2,3 are consecutive powers of the chosen root of unity."""
    def times(a: int, b: int) -> int:
        return 0 if a*b == 0 else 1+(a+b-2)%3
    for code, row in enumerate(product(range(4), repeat=4)):
        for k in range(-3, 4):
            def dim(a, b, c, d):
                if k == -3:
                    return 0
                if k == -2:
                    return 2 if times(a,d) != times(b,c) else int(any((a,b,c,d)))
                if k == -1:
                    return int(bool(a or c))
                return int(times(a,k) != b or times(c,k) != d)
            r = dim(*row[::-1])
            s = dim(*(times(x,x) for x in row[::-1]))
            yield code,k,r,s,r+s,int(k<=1)


def arithmetic() -> Iterator[Row]:
    """Multiply coefficient lists, then divide the full polynomial by the modulus."""
    for n, modulus in [(1,3), (2,7), (3,11), (4,19), (8,285)]:
        q = 1 << n
        for a,b in product(range(q),repeat=2):
            poly = 0
            for i in range(n):
                if a & (1<<i):
                    poly ^= b << i
            while poly >= q:
                poly ^= modulus << (poly.bit_length()-n-1)
            yield (n,a,b,(a+b)%q,a*b%q,a^b,poly,min(a,b),a+b,int(a+b>0),int(a*b>0))


def profiles() -> Iterator[Row]:
    """Predict all indistinguishable pairs using only clipped heights and total excess."""
    for p in [2, 3, 5]:
        for height in range(5):
            for w in range(height+1):
                for a,b,c,d in product(range(height+1),repeat=4):
                    def part(x,y):
                        return sum(max(u-v,0) for u,v in zip(x,y,strict=True))
                    x,y=(a,b),(c,d)
                    cx,cy=(min(a,w),min(b,w)),(min(c,w),min(d,w))
                    u,v=part(x,cx),part(y,cy)
                    xy=max(0,part(x,cy)-v)
                    yx=max(0,part(y,cx)-u)
                    yield p,height,w,a,b,c,d,u,v,int((cx,u)==(cy,v)),xy,yx


def patches() -> Iterator[Row]:
    """Compute exact tail sums in two arrangements of the same masses."""
    for end in range(1,9):
        scales=[j*2**j for j in range(1,end+1)]
        size=lcm(*scales)
        for nested in (0,1):
            for w in range(end+1):
                costs=[Fraction(1 if nested else j-w,scales[j-1]) for j in range(w+1,end+1)]
                units=sum(costs,Fraction(0))*size
                assert units.denominator==1
                lower=size//scales[w] if w<end else 0
                upper=sum(size//2**j for j in range(w+1,end+1))
                yield end,nested,w,size,int(units),lower,upper


TABLES = {
    "profiles": (profiles,13275),
    "patches": (patches,88),
    "grids": (grids, 363),
    "lengths": (lengths, 675),
    "depth": (depth, 7203),
    "interval": (interval, 35970),
    "extension": (extension, 1792),
    "arithmetic": (arithmetic, 65876),
    "powers": (powers, 11051),
    "rows": (rows, 11720),
    "matrix": (matrices, 29576),
    "scalar": (scalar, 976),
    "flags": (flags, 3655),
    "cyclic": (cyclic, 500),
    "identity": (identity, 6750),
    "support": (support, 500),
}


HEADERS = {
    "profiles": "prime,height,ceiling,x1,x2,y1,y2,excess_x,excess_y,same,best_xy,best_yx",
    "patches": "last,nested,ceiling,columns,above,guaranteed,reserved",
    "grids": "alphabet,success,width,count,total,missing",
    "lengths": "prime,n,a,b,t,xt,yt,difference,error,distance,answer",
    "depth": "p,a,b,c,d,rank0,rank1,rank2,len3",
    "interval": "prime,kind,a,b,c,d,source,rank_mod,local_rank,defect,projection,image_size,overlap,aug_size",
    "extension": "code,space,rank0,rank1,restriction,stable",
    "arithmetic": "n,a,b,ring_sum,ring_mul,field_sum,field_mul,trop_sum,trop_mul,bit_sum,bit_mul",
    "cyclic": "prime,q,n,t,primary_k,primary_c,extra_k,extra_c",
    "flags": "prime,code,a,b,c,d,e,f,first,second,third,rank,kernel",
    "identity": "prime,n,t,a,b,lhs,rhs",
    "matrix": "p,a,b,c,d,line,image,kernel,intersection,pull,pairs",
    "powers": "p,r,n,modulus,kernel,cokernel",
    "rows": "modulus,mask,a,b,step,projection,fibre,join,cut",
    "scalar": "p,k,n,modulus,kernel,image,index",
    "support": "prime,q,n,t,hits,visible,proper",
}


def executable() -> Path:
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT/"src/rust/target"))
    return target.resolve() / "release/beyond-fixed-marks-controls"


def check_table(name: str, data: bytes) -> int:
    """Reject a single incorrect cell or any mismatch of the enumerated domain."""
    generator, count = TABLES[name]
    actual = csv.reader(data.decode("ascii").splitlines())
    if next(actual, None) != HEADERS[name].split(","):
        raise ValueError(f"{name} column names differ")
    for i, (wanted, row) in enumerate(zip(generator(), actual, strict=True), 1):
        if tuple(map(int, row)) != wanted:
            raise ValueError(f"{name} case {i} expected {wanted}, found {row}")
    if i != count:
        raise ValueError(f"{name} expected {count} data rows, found {i}")
    return i


def compare(name: str, python_only: bool = False) -> int:
    data = (ROOT/"tests/fixtures"/(name+".csv")).read_bytes()
    n = check_table(name, data)
    if not python_only:
        live = subprocess.check_output([executable(), name])
        if live != data:
            raise ValueError(f"{name} Rust output differs from the fixture")
    print(f"{name} {n} rows {hashlib.sha256(data).hexdigest()}")
    return n


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--python-only", action="store_true", help="compare Python and fixtures only")
    args = p.parse_args()
    count = sum(compare(name, args.python_only) for name in TABLES)
    participants = "Python and fixtures" if args.python_only else "Python, Rust and fixtures"
    print(f"{count} exact rows agree across {len(TABLES)} tables ({participants}).")


if __name__ == "__main__":
    main()
