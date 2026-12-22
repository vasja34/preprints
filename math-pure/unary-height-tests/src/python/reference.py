"""Independent integer calculations for the eight finite control tables.

Regenerate with Python, read the stored fixtures, and compare the Rust output.
The formula model, bisection and syntax compiler are tested separately.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import os
import subprocess
from itertools import combinations, product
from math import gcd
from pathlib import Path
from typing import Iterator

ROOT = Path(__file__).resolve().parents[2]
MATRIX_PRIMES = (2, 3, 5, 7)
PLACES = (2, 3, 5, 7, 11)
Row = tuple[int, ...]


def plane_counts(first: str, second: str) -> dict[str, tuple[int, int]]:
    """Count images and zero fibres directly, with U spanned by 1000 and 0100."""
    if any(len(s) != 4 or set(s) - {"0", "1"} for s in (first, second)):
        raise ValueError("each generator must contain exactly four bits")
    if first == second or "0000" in (first, second):
        raise ValueError("choose distinct nonzero generators")
    a, b = int(first, 2), int(second, 2)
    pairs = [(x, x ^ y) for x in (0, 8, 4, 12) for y in (0, a, b, a ^ b)]
    return {
        name: (len({pair[i] for pair in pairs}), sum(pair[i] == 0 for pair in pairs))
        for name, i in (("z", 1), ("x", 0))
    }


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


TABLES = {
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
    return target.resolve() / "release/unary-height-tests-controls"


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
    group = p.add_mutually_exclusive_group()
    group.add_argument("--python-only", action="store_true", help="compare Python and fixtures only")
    group.add_argument("--planes", nargs=2, metavar=("V1", "V2"),
                       help="count the plane exercise for two four-bit generators of V")
    args = p.parse_args()
    if args.planes:
        try:
            counts = plane_counts(*args.planes)
        except ValueError as exc:
            p.error(str(exc))
        for name, (image, fibre) in counts.items():
            print(f"{name} first: {image} × {fibre} = {image * fibre}")
        return
    count = sum(compare(name, args.python_only) for name in TABLES)
    participants = "Python and fixtures" if args.python_only else "Python, Rust and fixtures"
    print(f"{count} exact rows agree across {len(TABLES)} tables ({participants}).")


if __name__ == "__main__":
    main()
