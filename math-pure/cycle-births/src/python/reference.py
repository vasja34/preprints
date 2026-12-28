"""Independent integer computations for the length tables and their inverse."""
from itertools import product, combinations
from pathlib import Path
from math import gcd
from functools import lru_cache
import os
import subprocess


def val(n, p):
    """Only nonzero Smith factors have a finite valuation."""
    if not n or p < 2:
        raise ValueError("need a nonzero integer and a valid prime")
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def determinant(A):
    if not A:
        return 1
    a = [list(row) for row in A]
    prev = sign = 1
    for j in range(len(a) - 1):
        k = next((r for r in range(j, len(a)) if a[r][j]), None)
        if k is None:
            return 0
        if j != k:
            a[k], a[j] = a[j], a[k]
            sign *= -1
        pivot = a[j][j]
        for i in range(j + 1, len(a)):
            for r in range(j + 1, len(a)):
                a[i][r] = (pivot*a[i][r]-a[i][j]*a[j][r]) // prev
        prev = pivot
    return sign*a[-1][-1]


def factors(a, b, e, r, s):
    # Rank-one and rank-two determinantal divisors.
    d = gcd(e, r, s)
    top = (d, abs(e*s)//d) if e*s else (d,)
    return ((a,), (e,), (gcd(a, b),), top, (s,))


def ranks(entries, p=0, k=1):
    if p == 0 and k != 1:
        raise ValueError("rational calculation uses one copy")
    def size(block):
        return sum(max(0, k-(val(x, p) if p else 0)) for x in block if x)
    a1, d1, a2, d2, rel = map(size, factors(*entries))
    return k-a1-d1, k-a1-d2+rel, 2*k-a2-d2


def cost(delta, u, v):
    # Integral circulation on the four states including the empty bar.
    a, x, b = delta
    assert min(a, b) >= 0 and x <= a+b
    cap = abs(x)+a+b
    return min(u*(abs(a-x+t)+abs(x-t))+v*(abs(b-t)+abs(t))
               for t in range(-cap, cap+1))


def circuit(number):
    if number < 2:
        raise ValueError("the binary construction starts at two")
    rows = []
    n = 0
    def vertex():
        nonlocal n
        n += 1
        return n
    def edge(i, j, kind):
        rows.append((i, j, kind))
    x = vertex()
    edge(x, 0, 1)
    first = None
    for digit in bin(number)[3:]:
        y = vertex()
        edge(y, 0, 0)
        edge(y, x, 2)
        if first is None:
            first = y
        z = vertex()
        edge(z, x, 0)
        edge(z, y, 1)
        x = vertex()
        edge(x, 0, 1)
        edge(x, z, 2)
        if digit == '1':
            z = vertex()
            edge(z, x, 0)
            edge(z, first, 1)
            x = vertex()
            edge(x, 0, 1)
            edge(x, z, 2)
    edge(x, 0, 0)
    assert len(rows) == 2*n
    result = []
    for i, j, kind in rows:
        result.append([(int(i == v)-int(j == v))*int(kind in (d, 2))
                       for v in range(1, n+1) for d in range(2)])
    return result


def four(change):
    edges = [(0, 1, 0), (2, 3, 0), (0, 2, 1), (1, 3, 1),
             (0, 3, 2), (1, 2, 0 if change else 2)]
    return [[(int(j == k)-int(i == k))*int(c in (u, 2))
             for k in (1, 2, 3) for u in range(2)] for i, j, c in edges]


@lru_cache(None)
def projected(m, j, mask):
    # Compute the gcd of all maximal-rank nonzero minors of the selected rows.
    V = [0] + [m**d for d in range(j)]
    rows = [[(1 << (V[c+1]-V[c])) if i == c else int(i == c+1)
             for c in range(j)] for i in range(j+1) if mask & (1 << i)]
    for r in range(min(j, len(rows)), 0, -1):
        g = 0
        for I in combinations(range(len(rows)), r):
            for J in combinations(range(j), r):
                g = gcd(g, determinant([[rows[i][v] for v in J] for i in I]))
                if g == 1:
                    return 0
        if g:
            return val(g, 2)
    return 0


def schedule(L, m):
    V = [m**d for d in range(L)]
    ticks = [V[-1]//v for v in V]+[0]
    prev = {2**(L+1)-1: 0}
    separate = 0
    for j in range(1, L+1):
        w = ticks[j-1]-ticks[j]
        gains = {r: projected(m, j, r)*w for r in range(2**(L+1))}
        separate += max(gains.values())
        prev = {r: gains[r]+max(y for t, y in prev.items() if r & t == r)
                for r in gains}
    return V[-1], max(prev.values()), separate


def invert(data):
    # The first zero after the changes is a possible torsion depth.
    a = [0]+list(data)+[0, 0]
    g = [2*a[i]-a[i-1]-a[i+1] for i in range(1, len(a)-1)]
    x = [max(0, -d) for d in g]
    y = [max(0, d) for d in g]
    def loss(arr, k):
        return sum(min(k, j)*m for j, m in enumerate(arr, 1))
    price = loss(x, len(g))
    assert price == loss(y, len(g))
    assert all(loss(y, k)-loss(x, k) == f for k, f in enumerate(a))
    return x, y, price


def controls():
    rows = []
    def row(*values):
        rows.append(" ".join(map(str, values)))
    for entries in product(range(-2, 3), repeat=5):
        a, b, e, r, s = entries
        if a*e or a*r+b*s:
            continue
        rational = ranks(entries)
        for p, k in [(2, 1), (2, 2), (2, 3), (3, 1), (5, 1), (7, 1)]:
            now = ranks(entries, p, k)
            prev = ranks(entries, p, k-1)
            delta = [u-v-w for u, v, w in zip(now, prev, rational)]
            w = cost(delta, 5, 2)
            assert w >= 5*delta[0]+2*delta[2]
            row("table", *entries, p, k, *now, *delta, w)
    for p in (2, 3, 5, 7):
        def diff(exponent):
            return max(2-exponent, 0)-max(1-exponent, 0)
        row("middle", p, diff(0)-2*diff(1)+diff(2))
    for m, p, k in product((1, 6, 12, 18, 20), (2, 3, 5), range(1, 6)):
        image = max(0, k-val(m, p))
        row("flash", m, p, k, image, 4*k-image, 8*k)
    for h, k in product(range(1, 7), repeat=2):
        def response(q, bit):
            return 2*k + max(0, k-q+bit)
        x = response(h, 1)+response(h+1, 0)
        y = response(h, 0)+response(h+1, 1)
        row("hidden", h, k, x, y, x-y)
    for f in product((-1, 0, 1), repeat=5):
        x, y, price = invert(f)
        row("inverse", *f, *x, *y, price)
    for c in (0, 1):
        row("graph", c, abs(determinant(four(c))))
    for n in range(2, 51):
        matrix = circuit(n)
        row("digits", n, len(matrix), abs(determinant(matrix)))
    for L in range(1, 7):
        for m in (2, 3):
            for mask in range(2**(L+1)):
                row("projection", L, m, mask, projected(m, L, mask))
            row("order", L, m, *schedule(L, m))
    return rows

if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 2779
    assert len(set(rows))==len(rows)
    print("2,779 length, transport, inverse, fluctuation, graph and order checks.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"cycle-births-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Python and Rust agree on every labelled record.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
