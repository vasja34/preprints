"""Recover the archived representative from the discriminant residue.
Inspect evaluation with the entire finite rectangle, including every tie.
"""

from functools import lru_cache
from math import gcd, isqrt, lcm

from sheets import make, require


@lru_cache(None)
def valid(m):
    return {(-r * r) % (4 * m) for r in range(2 * m)}


def points(m, d):
    t = d % 2
    # List solutions of (2x-t)^2=-D, modulo 4m, reduced modulo 2m.
    return sorted(
        {
            ((r + t) // 2) % m
            for r in range(2 * m)
            if (r * r + d) % (4 * m) == 0 and (r + t) % 2 == 0
        }
    )


def cells():
    for m in range(49):
        for n in range(1, 65):
            for t in (1, 0):
                d = 4 * n - t * t
                xs = points(m, d)
                if xs:
                    a = xs[0]
                    yield m, d, t, n, xs, (a, (a * (t - a) - n) // m, m, t - a)
                else:
                    yield m, d, t, n, [], ()


def spectrum():
    yield "level,delta,trace,det,admissible,a,b,c,d"
    for m, d, t, n, xs, op in cells():
        yield m, d, t, n, int(bool(xs)), *(op or ("",) * 4)


def area(op, x, y):
    a, b, c, d = op
    return x * (c * x + d * y) - y * (a * x + b * y)


def search(op):
    a, b, c, d = op
    spread = -((a - d) ** 2) - 4 * b * c
    require(spread > 0, "The index search needs positive Delta")
    bound = min(abs(area(op, 1, 0)), abs(area(op, 0, 1)))
    p = isqrt(4 * abs(b) * bound // spread)
    q = isqrt(4 * abs(c) * bound // spread)
    least = min(abs(area(op, x, y)) for x in range(-p, p + 1) for y in range(-q, q + 1) if x or y)
    content = gcd(area(op, 1, 0), area(op, 0, 1), area(op, 1, 1))
    require(0 < least <= bound and least % content == 0, "minimum failure")
    return spread, content, p, q, least, abs(area(op, 0, 1))


def inspect(m, op):
    yield "m,a,b,c,d,delta,content,X,Y,minimum,at_e"
    yield m, *op, *search(op)


def indices():
    yield (
        "line,m,delta,t,n,a,b,c,d,roots,content,X,Y,minimum,at_e,new_a,new_b,new_c,"
        "new_d,new_at_e,offset,least,new_offset,new_least"
    )
    for line, (m, delta, t, n, xs, op) in enumerate(cells(), 2):
        if not xs:
            continue
        spread, *info = search(op)
        require(spread == delta, "discriminant")
        v = make(m, "compressed")
        for x in xs:
            other = x, -1, x * x - t * x + n, t - x
            a, b, c, d = other
            require(a * d - b * c == n and a + d == t and c % m == 0, "constructor")
            require(area(other, 0, 1) == 1, "chosen evaluation")
            if x == op[0]:
                chosen = other
        k, _, s = v.solve(op)
        z, _, r = v.solve(chosen)
        yield (
            line,
            m,
            delta,
            t,
            n,
            *op,
            len(xs),
            *info,
            *chosen,
            1,
            k,
            min(map(min, s)),
            z,
            min(map(min, r)),
        )


def inclusion():
    yield "source,target,bound,subset,first_difference"
    for n in range(1, 49):
        for m in range(1, 49):
            b = 4 * lcm(n, m)
            first = next(
                (
                    i
                    for i in range(1, b + 1)
                    if i % (4 * n) in valid(n) and i % (4 * m) not in valid(m)
                ),
                0,
            )
            require((n % m == 0) == (first == 0), "level comparison")
            yield n, m, b, int(first == 0), first


def collisions():
    yield "delta_cap,precision_cap,positive_level,delta,modulus,reduced_entry,answer"
    for h in [4, 8, 12]:
        queries = [d for d in range(1, h + 1) if d % 4 in (0, 3)]
        m = lcm(1, 2, 3, 4, *(d * d for d in queries))
        for d in queries:
            for q in range(1, 5):
                require(m % (d * d) == 0 and d not in valid(d * d), "finite membership")
                yield h, 4, m, d, q, m % q, 0


def commutators():
    yield "level,multiplier,c11,c12,c21,c22,negative_square"
    for m in range(49):
        for k in range(17):
            x, y = 1, -m * k
            for u, v in [(1, 0), (0, 1)]:
                require((x * y * u, x * y * v) == (-m * k * u, -m * k * v), "commutator square")
            yield m, k, 0, x, y, 0, -x * y


def grid():
    yield "k,h,x,y,tx,ty,tile,minimum,west"
    for k in range(1, 13):
        for h in range(1, k + 1):
            if k % h:
                continue
            p = k // h
            for x in range(-4, 5):
                for y in range(-4, 5):
                    if not (x or y):
                        continue
                    tile = h * ((p * x) ** 2 + y * y)
                    # A horizontal vector in the span needs alpha*y=-beta*tx2.
                    step = tile // gcd(y, h * p * p * x)
                    yield k, h, x, y, -h * y, k * p * x, tile, h, int(step == 1)


def squares():
    yield "delta,first,excess,radius,count,bands"
    for d in range(3, 257):
        if d % 4 not in (0, 3):
            continue
        mu = (d + 3) // 4
        t = d % 2
        costs = {}
        for x in range(-2 * mu, 2 * mu + 1):
            for y in range(-isqrt(4 * mu // d), isqrt(4 * mu // d) + 1):
                v = x * x + t * x * y + mu * y * y
                costs[v] = costs.get(v, 0) + 1
        for x in range(-isqrt(mu), isqrt(mu) + 1):
            costs[x * x] -= 1
        first = min(i for i in costs if costs[i])
        require(d == 4 * first - (costs[first] == 4), "excess inverse")
        for r in [1, 2, 4, 8, 16, 32]:
            count = sum(
                1
                for x in range(-2 * r, 2 * r + 1)
                for y in range(-2 * r, 2 * r + 1)
                if abs(2 * x + t * y) <= 2 * r and d * y * y <= 4 * r * r
            )
            yield d, first, costs[first], r, count, (count - 2 * r) // (4 * r)
