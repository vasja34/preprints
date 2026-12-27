"""Independent calculations for the arithmetic, transport and geometric junctions."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, zip_longest
from math import factorial, gcd
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
EDGES = ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2))
BASIS = (1, 2, 3)


def require(test, why):
    if not test:
        raise ValueError(why)


def valuation(f, p):
    require(f != 0 and p in (2, 3, 5, 7), "Use a nonzero integer and a displayed prime")
    d = 0
    while f % p == 0:
        f //= p
        d += 1
    return d


def integrated(scores, slots):
    """Integral of the top fraction of the centered quantile, in score units."""
    order = sorted(scores, reverse=True)
    n = len(order)
    return (F(sum(order[:slots])) - F(sum(order)*slots, n))/n


def price(scores, slots, rank=1):
    require(len(scores) == 4 and slots in (1, 2, 3), "four cards, one to three slots")
    a = F(slots, 4)
    return rank * integrated(scores, slots) / (4*a*(1-a))


def recover(prices, rank):
    require(rank > 0 and len(prices) == 3, "no calibrated inverse")
    profile = [F(0)] + [F(p)*i*(4-i)/(4*rank) for i, p in enumerate(prices, 1)] + [F(0)]
    return [4*(v-u) for u, v in zip(profile, profile[1:])]


def direct_repair(p, u, v, gaps):
    """Work with actual ordered atoms. Use one transport plan per sector."""
    def deltas(x):
        return [F(b)-a for a,b in zip(x,x[1:])]

    def sweep(source, sink):
        flux = 0
        cost = 0
        for j, (s, t) in enumerate(zip(source, sink)):
            flux += s-t
            if j < len(gaps):
                cost += gaps[j]*abs(flux)
        require(flux == 0, "incomplete transport plan")
        return cost

    mu, a, b = map(deltas, (p, u, v))
    x = [(q+l-r)/2 for q,l,r in zip(mu, a, b)]
    y = [q-l for q,l in zip(mu,x)]
    require(min(x+y) >= 0, "negative mass in the proposed repair")
    return sweep(a,x)+sweep(b,y)


def incidence_rank(negative, kept, mod2=False):
    """Independent row reduction over Q or F2, including zero columns."""
    a = [[F(0)]*5 for _ in range(4)]
    for j, (u, v) in enumerate(EDGES):
        if kept & (1 << j):
            a[u][j] = F(1)
            a[v][j] = F(1 if mod2 or negative & (1 << j) else -1)
    rank = 0
    for j in range(5):
        i = next((i for i in range(rank, 4) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[rank] = a[rank], a[i]
        row = [x/a[rank][j] for x in a[rank]]
        for i in range(rank+1, 4):
            t = a[i][j]
            a[i] = [x-t*y for x,y in zip(a[i], row)]
            if mod2:
                a[i] = [x % 2 for x in a[i]]
        rank += 1
    return rank


def rank_gap(negative, kept):
    return incidence_rank(negative, kept) - incidence_rank(negative, kept, True)


def response(negative, p, chord=True):
    n = 5 if chord else 4
    return sum(rank_gap(negative, k)*p**k.bit_count()*(1-p)**(n-k.bit_count())
               for k in range(1 << n))


def bit_rank(label, k):
    """Binary elimination on rows, with no nullspace enumeration."""
    pivots = {}
    for _ in range(k):
        row = label & ((1 << k)-1)
        label >>= k
        while row:
            s = row.bit_length()
            if s not in pivots:
                pivots[s] = row
                break
            row ^= pivots[s]
    return len(pivots)


def gl_labels():
    """Matrix columns are the images of the vectors 01 and 10."""
    vertices = [tuple(BASIS[(i + sign*j) % 3] for j in range(3))
                for sign in (1, -1) for i in range(3)]
    return [(a & 1) + 2*(b & 1) + 2*(a & 2) + 4*(b & 2) for a,b,_ in vertices]


def normal_bounds(x):
    """Taylor enclosure with a Machin-formula check on the density at zero."""
    def atan(x,n):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n+1))

    def primitive(n):
        return sum((-1)**i * x**(2*i+1)/(2**i * factorial(i) * (2*i+1))
                   for i in range(n+1))

    require(x >= 0, "the enclosure is used on the nonnegative axis")
    lo = 16*atan(F(1,5),5)-4*atan(F(1,239),2)
    hi = 16*atan(F(1,5),6)-4*atan(F(1,239),1)
    a, b = F(3989,10000), F(399,1000)
    require(2*hi*a*a < 1 < 2*lo*b*b and primitive(19) >= 0, "density bound")
    return F(1,2)-b*primitive(20), F(1,2)-a*primitive(19)


def finite_rows():
    for p in (2,3,5,7):
        for h in range(1,5):
            for f in range(1,91):
                yield ("image", p, h, f, p**max(0, h-valuation(f,p)))
    for key in range(7**4):
        values = [key//7**i % 7-3 for i in range(4)]
        prices = [price(values, i) for i in (1,2,3)]
        back = recover(prices, F(1))
        require(back == sorted((x-F(sum(values),4) for x in values), reverse=True), key)
        yield ("cards", key, *(p*24 for p in prices))
    for s in (1,2,3):
        base = F(min(s,2)-1,4)
        for i in range(5):
            # Interpolation through the three anchors (including zero and one).
            a = min(F(i,s), F(4-i,4-s))
            b = F(i,4)-a*F(s,4)
            first, second = base*a+b/2, F(s-1,4)*a-base*a+b/2
            yield ("mass", s, i, first*24, second*24)
    for signs in range(32):
        for kept in range(32):
            yield ("graph", signs, kept, rank_gap(signs,kept))
    for k in (1,2,3,4):
        for bits in range(1 << (k*k)):
            nullity = k-bit_rank(bits,k)
            yield ("binary", k, bits, 2**nullity, (2**k-2**nullity)*2**(k-1))
    labels = gl_labels()
    for i,j in combinations(range(6),2):
        r = bit_rank(labels[i]^labels[j],2)
        require(r == (2 if i//3 == j//3 else 1), (i,j))
        yield ("pair", i, j, 6 if r == 2 else 4)
    for mask in range(8):
        n = (1,16,64,64)[mask.bit_count()]
        yield ("words", mask, n, n)
    # The first image occupies one coordinate line, the second both.
    yield ("mask", 3, 3**2)


def sector_reports(slots, rank):
    """Read both arms at each upper mass for the four-card scalar model."""
    require(slots in (1, 2, 3) and 0 <= rank <= 1, "scalar balance and rank")
    alpha = F(slots, 4)
    anchors = ((F(min(slots, 2))-rank)/4, F(max(0, slots-2), 4))

    def arm(p, x):
        if p <= alpha:
            return p*x/alpha
        return x+(p-alpha)*(F(1, 2)-x)/(1-alpha)

    masses = [F(i, 4) for i in range(5)]
    return (masses, *([arm(p, x) for p in masses] for x in anchors))


def contrast(scores, slots, r):
    """Use two sign columns from their actual joint table, without a cost formula."""
    order = sorted(scores, reverse=True)
    p, u, v = sector_reports(slots, r)
    plus = [(a+b)/2 for a, b in zip(u, v)]
    minus = [a-b for a,b in zip(p, plus)]
    support = [(order[i], sign, table[i+1]-table[i])
               for sign,table in ((1,plus), (-1,minus)) for i in range(4)]
    require(all(m >= 0 for _,_,m in support), "signed mass")

    def variance(k):
        mean = sum(m*(x+k*s) for x,s,m in support)
        return sum(m*(x+k*s-mean)**2 for x,s,m in support)

    return variance(1), variance(-1)


def check_rows(lines):
    counts = Counter()
    for j, (row, line) in enumerate(zip_longest(finite_rows(), lines), 1):
        expected = " ".join(map(str,row)) if row else None
        require(row is not None and line == expected,
                f"row {j} expects {expected!r}, received {line!r}")
        counts[row[0]] += 1
    require(dict(counts) == dict(image=1440, cards=2401, mass=15, graph=1024,
                                 binary=66066, pair=15, words=8, mask=1), counts)
    return counts


def check_repair():
    count = 0
    for scores in product(range(-2, 3), repeat=4):
        order = sorted(scores, reverse=True)
        gaps = [a-b for a,b in zip(order,order[1:])]
        for rank in (F(0),F(1,3),F(1)):
            costs = []
            for s in (1,2,3):
                reports = sector_reports(s,rank)
                direct = direct_repair(*reports, gaps)
                v1, v2 = contrast(scores,s,rank)
                require(direct == price(scores,s,rank) == (v2-v1)/4,
                        (scores,s,rank,direct,v1,v2))
                costs.append(direct)
                count += 1
            if rank:
                require(recover(costs, rank) == [x-F(sum(scores),4) for x in order], costs)
    return count


def check_affine():
    # Invert each evaluation pair on a basis of its two-dimensional source.
    pairs = 0
    for a, b in combinations(range(101), 2):
        require(gcd(b-a,101) == 1, "repeated abscissa")
        for slope, intercept in ((0,1),(1,0)):
            x, y = (a*slope+intercept)%101, (b*slope+intercept)%101
            m = (y-x)*pow(b-a,-1,101)%101
            require((m, (x-a*m)%101) == (slope,intercept), (a,b))
        pairs += 1
    require(pairs == 5050 and 1-F(pairs,101**2) == F(51,101), "union lower bound")
    require(normal_bounds(F(58,25))[0] > F(1,100) > F(1,101), "lower tail")
    require(F(71,50)**2 > 2 and F(58,25)-F(71,50)*F(4,5) > F(59,50), "argument")
    require(normal_bounds(F(4,5))[1] < F(212,1000), "auxiliary tail")
    require(normal_bounds(F(59,50))[1] < F(120,1000), "lost mass")
    require(F(212+120,1000) < F(1,3) < F(51,101), "separation")
    return pairs


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--cards", nargs=4, type=int, metavar="SCORE",
                      help="run one four-score experiment without Rust")
    args.add_argument("--rank", type=F, help="known scalar image fraction for --cards, from 0 to 1")
    opts = args.parse_args()
    if opts.cards is not None:
        r = F(1) if opts.rank is None else opts.rank
        if not 0 <= r <= 1:
            args.error("use a scalar rank between 0 and 1")
        order = sorted(opts.cards, reverse=True)
        gaps = [u-v for u,v in zip(order,order[1:])]
        prices = []
        for s in (1,2,3):
            cost = direct_repair(*sector_reports(s,r),gaps)
            v1,v2 = contrast(opts.cards,s,r)
            require(cost == price(opts.cards,s,r) == (v2-v1)/4, "incompatible readings")
            prices.append(cost)
            print("Balance", F(s,4), "| cost", cost, "| variances", v1, v2)
        if r:
            print("Centered scores", *recover(prices,r))
        else:
            print("Rank zero. No inverse.")
        return
    if opts.rank is not None:
        args.error("use --rank with --cards")
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT/"src/rust/target"))
    exe = target/"release/microscope-telescope-controls"
    if not exe.is_file():
        raise SystemExit("Build the Rust controls first with bash src/verify_results.sh --quick")
    rows = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
    counts = check_rows(rows.stdout.splitlines())
    print("Rust and Python agree on", sum(counts.values()), "rows", dict(counts))
    print("Transport, quantile and signed table agree in", check_repair(), "cases")
    print("Affine coordinates invert for", check_affine(), "pairs. Three rational tail enclosures pass.")


if __name__ == "__main__":
    main()
