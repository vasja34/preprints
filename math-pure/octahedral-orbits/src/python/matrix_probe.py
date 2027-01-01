#!/usr/bin/env python3
"""Independent finite control. Enumerate projective matrices, not Gram records.

No polynomial certificates, root tables or Lean results are read. Each
nonzero 2 by 2 matrix is scaled to first nonzero entry 1. The stabilizer is
generated from two matrices. The most expensive default case has 5,177,544
projective matrices. Nothing printed here is used to prove a Lean theorem.
"""
from argparse import ArgumentParser
from itertools import combinations, product
import json
from math import isqrt


def run(p):
    if p < 11 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        raise ValueError("An odd prime greater than 7 is required")
    if p % 8 not in (3, 5) or p > 173:
        raise ValueError("This finite control requires a prime in 3,5 mod 8 up to 173")
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]

    def norm(a, b, c, d):
        a, b, c, d = a % p, b % p, c % p, d % p
        s = inv[a or b]
        if not s:
            raise ArithmeticError("singular matrix")
        return (int(a != 0), s*b % p, s*c % p, s*d % p)

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return norm(a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

    def adj(x):
        a, b, c, d = x
        return d, -b, -c, a

    def idx(x):
        a, b, c, d = x
        return ((b if a else p)*p+c)*p+d

    def matrices():
        for b in range(p):
            for c in range(p):
                skip = b*c % p
                for d in range(p):
                    if d != skip:
                        yield (1,b,c,d)
        for c in range(1,p):
            for d in range(p):
                yield (0,1,c,d)

    x, y = next((i,j) for i,j in product(range(p), repeat=2) if (i*i+j*j+1)%p == 0)
    gens = (norm(1+x,y,y,1-x), norm(1+x-y,1+y+x,-1+y+x,1-x+y))
    I = (1,0,0,1)
    H = {I}
    todo = [I]
    while todo:
        item = todo.pop()
        for g in gens:
            r = mul(item, g)
            if r not in H:
                H.add(r)
                todo.append(r)
    assert len(H) == 24
    HH = {a: {} for a in H if a != I}
    seen = bytearray((p+1)*p*p)
    degree = 0
    size = 0
    support = {}
    for t in matrices():
        size += 1
        if seen[idx(t)]:
            continue
        degree += 1
        for h in H:
            index = idx(mul(t, h))
            assert not seen[index]
            seen[index] = 1
        K = frozenset(mul(mul(t,h), adj(t)) for h in H)
        overlap = K.intersection(H) - {I}
        if not overlap:
            continue
        assert K not in support
        support[K] = t
        for a in overlap:
            for b in K:
                HH[a].setdefault(b, []).append(K)
    assert size == p*(p*p-1) == 24*degree
    assert sum(seen) == size

    patterns = 0
    circuits = 0
    witness = None
    for a,b in combinations(sorted(H-{I}),2):
        ab = mul(adj(a), b)
        for c in sorted(HH[a].keys() & HH[b].keys() - H):
            ac = mul(adj(a), c)
            ts = [T for T in HH[a][c] if b not in T]
            us = [U for U in HH[b][c] if a not in U]
            vs = [V for V in HH[ab].get(ac,()) if a not in V]
            if not (ts and us and vs):
                continue
            patterns += 1
            for T,U,V in product(ts,us,vs):
                if any(mul(adj(a),d) in V for d in H & T & U):
                    continue
                circuits += 1
                if witness is None:
                    # Inputs vH,uH,tH,H. Outputs avH,uH,tH,H.
                    v, u, t = support[V], support[U], support[T]
                    src, dst = [v,u,t,I], [mul(a,v),u,t,I]
                    w = [I,a,b,c]
                    def hit(g, k):
                        return mul(adj(dst[k]), mul(g,src[k])) in H
                    assert all(hit(g,k) == (i!=k) for i,g in enumerate(w) for k in range(4))
                    assert all(not all(hit(g,k) for k in range(4)) for g in H)
                    witness = dict(inputs=src, outputs=dst, deletion=w)
                break
    return dict(prime=p, group="PGL", order=size, degree=degree,
                incident=len(support), dissent_patterns=patterns,
                patterns_with_obstruction=circuits, first_obstruction=witness)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("primes", nargs="*", type=int, default=[11,13,19,29,43,173])
    for p in parser.parse_args().primes:
        record = run(p)
        print(json.dumps(record, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
