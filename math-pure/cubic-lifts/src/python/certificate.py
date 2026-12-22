"""Rebuild the contact witnesses used by the kernel.

The certificate generator only searches. The Lean proof checks each
abscissa, the signs of the slopes, the coverage of residue classes and
the range of primes without invoking this program.
"""

from collections import defaultdict
from math import isqrt


def primes(low=41, high=499):
    return [p for p in range(low, high + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def powers(p):
    for g in range(2, p):
        indices = {pow(g, i, p): i for i in range(p-1)}
        if len(indices) == p-1:
            return g, sum(indices[r] << (9*(p-1-r)) for r in range(1, p))
    raise ValueError(f"No generator found at {p}")


def representatives(p, g):
    for k in range(p):
        for r in (1, g):
            yield (r*r*k % p, r**3*k % p)
    for i in range(4):
        yield (pow(g, i, p), 0)
    for i in range(6):
        yield (0, pow(g, i, p))


def words(p, g):
    # For each nonzero ordinate pair use BOTH signs. Keep the smaller
    # slope representative and collect distinct abscissae in increasing order.
    count = (p+42)//43
    ordinates = {y*y % p: y for y in range(1, (p+1)//2)}
    inverses = {t: pow(2*y, -1, p) for t, y in ordinates.items()}
    for a, b in representatives(p, g):
        if (4*a**3+27*b*b) % p == 0:
            yield 0
            continue
        buckets = defaultdict(list)
        for x in range(p):
            f = (x**3+a*x+b) % p
            if f in inverses:
                m = (3*x*x+a)*inverses[f] % p
                if m and 3*x % p != m*m % p:
                    buckets[min(m, p-m)].append(x)
        slopes = sorted(m for m, xs in buckets.items() if len(xs) >= 2)
        if len(slopes) < count:
            raise ArithmeticError((p, a, b, len(slopes)))
        triples = ((m, *buckets[m][:2]) for m in slopes[:count])
        yield sum((m+(x << 9)+(y << 18)) << (27*i)
                  for i, (m, x, y) in enumerate(triples))


def theorem(p):
    g, t = powers(p)
    body = ",\n    ".join(hex(w) for w in words(p, g))
    return (f"theorem field_{p} : covered {p} := by\n"
            f"  refine ⟨{g}, {hex(t)}, [\n    {body}], ?_⟩\n"
            "  decide +kernel\n")


def module(prime_list):
    return ("module\n\npublic import CubicLifts.Raw\n\n"
            "/-! Contact witnesses, reproducible with certificate.py. -/\n\n"
            "@[expose] public section\nnamespace CubicLifts.Raw\n\n"
            "set_option maxRecDepth 8192\n"
            "set_option maxHeartbeats 12000000\n\n"
            + "\n".join(map(theorem, prime_list))
            + "\nend CubicLifts.Raw\n")


def batches():
    ps = primes()
    for i in range(0, len(ps), 6):
        batch = ps[i:i+6]
        yield f"Witnesses{batch[0]:03d}", batch
