"""Independent reference computations for the finite examples.

The height routine tries all coefficient digits on the two old abscissae.
It uses the defining equations and separately checks the discriminants.
The quintic control works with evaluation rows and interpolation.
"""
from collections import Counter
from itertools import product
from math import prod

from census import need, slopes, tables


def affine(q, A, B):
    ys = {}
    for y in range(q):
        ys.setdefault(y*y % q, []).append(y)
    return [(x, y) for x in range(q) for y in ys.get((x*(x*x+A)+B) % q, ())]


def histogram(q, points, u, v):
    result = [0]*q
    for x, y in points:
        result[(u*x+v*y) % q] += 1
    return tuple(result)


def remainder(p, counts):
    """Monic long division by 1 + X^h + ... + X^((p-1)h)."""
    result = list(counts)
    q, h = len(counts), len(counts)//p
    for j in reversed(range(q-h, q)):
        lead = result[j]
        if lead:
            for i in range(j, -1, -h):
                result[i] -= lead
    need(not any(result[-h:]), "Elimination")
    return tuple(result[:-h])


def directions():
    p, q = 37, 1369
    contact = slopes(p, 0, 9, *tables(p))
    need(None not in contact and len(contact) == 25 and all(len(xs) == 1 for xs in contact.values()),
         "Contact census at 37")
    original = affine(q, 0, 9)
    alternatives = {}
    # One chart for unit ordinate coefficient. The second chart includes
    # zero and all nonzero multiples of p as ordinate coefficients.
    tested = 0
    for u, v in [(-m, 1) for m in range(q)] + [(1, p*j) for j in range(p)]:
        m = -u % p if v == 1 else None
        x = next(iter(contact.get(m, {})), 0)
        if x not in alternatives:
            alternatives[x] = affine(q, p, (9-p*x) % q)
        need(histogram(q, original, u, v) == histogram(q, alternatives[x], u, v),
             "Full profile differs", u, v, x)
        tested += 1
    return tested


def discriminant(A, B, m, t):
    b, c, d = -m*m, A-2*m*t, B-t*t
    return b*b*c*c - 4*c*c*c - 4*b*b*b*d - 27*d*d + 18*b*c*d


def projection_trials():
    for p, a, b in ((23, 1, 4), (41, 1, 1)):
        # Search in (x,y) order with signed slopes for this control.
        by_slope = {}
        for x, y in affine(p, a, b):
            need(y, "Expected a rootless cubic", p)
            m = (3*x*x+a)*pow(2*y, -1, p) % p
            if m and (3*x-m*m) % p:
                if m in by_slope:
                    left = by_slope[m]
                    right = x
                    break
                by_slope[m] = x
        else:
            raise ArithmeticError("No contact pair")
        for e in (2, 3):
            q = p**e
            for A, B in ((a, b), (a+p, b+2*p), (q-p+a, q-2*p+b)):
                points = affine(q, A, B)
                need(not any(remainder(p, histogram(q, points, 1, 0))), "Horizontal", p, e)
                counts = histogram(q, points, -m, 1)
                basis = remainder(p, counts)
                roots = {}
                for x, y in points:
                    if not (3*x*x+A-2*m*y) % q and x % p in (left, right):
                        need(x % p not in roots, "Repeated lift")
                        roots[x % p] = (y-m*x) % q
                xs = left, right
                heights = tuple(roots[x] for x in xs)
                for t in heights:
                    h = q//p
                    blocks = [(r, list(basis[r::h])+[0]) for r in range(t % p, h, p)
                              if any(basis[r::h])]
                    (r, row), = blocks
                    target = max(row) if e == 2 else sum(row)//p
                    need(row.count(target) == 1 and r+row.index(target)*h == t, "Height", p, t)
                old = a, b
                for digit in range(1, e):
                    d = p**digit
                    next_pairs, direct = [], []
                    for da, db in product(range(p), repeat=2):
                        c, f = old[0]+da*d, old[1]+db*d
                        if not any((x**3+c*x+f-(m*x+t)**2) % (d*p)
                                   for x, t in zip(xs, heights, strict=True)):
                            direct.append((c, f))
                        if not any(discriminant(c, f, m, t) % (d*p) for t in heights):
                            next_pairs.append((c, f))
                    need(direct == next_pairs, "Two digit criteria", p, old)
                    old, = next_pairs
                    # Recover x independently using the derivative equation.
                    new_xs = []
                    for x, t in zip(xs, heights, strict=True):
                        xnew, = [r for r in range(x, p*d, d)
                                 if not (3*r*r+old[0]-2*m*(m*r+t)) % (p*d)]
                        need(not (xnew**3+old[0]*xnew+old[1]-(m*xnew+t)**2) % (p*d),
                             "Critical row")
                        new_xs.append(xnew)
                    xs = tuple(new_xs)
                need(old == (A, B), "Wrong lift")
                yield (p, e, m, *heights, A, B), basis


def quintic():
    p = 11
    data = []
    for x in range(p):
        for t in range(p):
            y = 9*x+t
            f = x**5+x**3+2*x+5
            if not (f-y*y) % p and not (5*x**4+3*x*x+2-18*y) % p:
                need(y % p and (20*x**3+6*x-162) % p, "Ordinary contact", x, t)
                data.append((x, t, (f-y*y)//p, pow(2*y, -1, p)))
    need([(x, t) for x, t, _, _ in data] == [(1, 5), (2, 8), (5, 7), (7, 6), (9, 0)],
         "Quintic contacts")
    # Interpolate through each possible ordered set of five height digits.
    # Embedded residuals at the five old abscissae give five values of a
    # degree-four polynomial. Use polynomial interpolation at five new points.
    nodes = [x for x, *_ in data]
    rows = [[prod(r-y for y in nodes if y != x)*pow(prod(x-y for y in nodes if y != x), -1, p) % p
             for x in nodes] for r in range(5)]
    seen = set()
    for digits in product(range(p), repeat=5):
        values = [(d*pow(inv, -1, p)-offset) % p
                  for d, (_, _, offset, inv) in zip(digits, data, strict=True)]
        seen.add(tuple(sum(w*y for w, y in zip(row, values, strict=True)) % p for row in rows))
    need(len(seen) == 11**5, "Quintic distinct values")
    return len(seen)


def rank_failures():
    cases = [(3, 2, lambda x: (x*x-1)**2+1, lambda x: x, 3, 6),
             (3, 2, lambda x: x*x, lambda x: 1, 3, 6),
             (5, 3, lambda x: 1+x**3, lambda x: 1+x, 5, 30)]
    for p, e, f, h, u, v in cases:
        q = p**e
        def profile(z):
            sizes = Counter((f(x)+z*h(x)) % q for x in range(q))
            return tuple(sizes[t*t % q] for t in range(q))
        need(u != v and profile(u) == profile(v), "Rank obstruction", p, e)
    return len(cases)
