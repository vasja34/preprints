"""Run the small exact experiments in the paper. No third-party modules needed."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess

import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cards as c

# Fingerprints of the six complete, ordered, independently reproducible data streams.
DIGESTS = {
    "four": "1582b9f4bb29f92475e8100fcfbaf9f04624f68f9fdfd9f5dce8551df238c593",
    "grid": "14d2ba1f0cf65c4676cc1a0d53e77b224662c4200455b464f88dadb1a18dbc12",
    "ranks": "096fff9e75bc8b6d279951fc75fecf2031e806801a76346498768f72e30de011",
    "probes": "043191b650cdd0580dc6318f20f271992ad76afe32e0e016aa5b054852c52ccb",
    "graphs": "ece3b9471a151beac17758968ec884572419b4a7c658fc81319f0356d9a5767d",
    "strict": "5c379b1df5be89bbb867ae44e8f9b283beba3b4d092523ece4b86cc135a7458e",
}


def grid():
    """Squared gaps by product recurrence in base five."""
    yield "dim,x,y,sq\n"

    def gap(d, x, y):
        return (x % 5 - y % 5)**2 + gap(d-1, x//5, y//5) if d else 0

    for d in range(1, 5):
        for a, b in product(range(5**d), repeat=2):
            yield f"{d},{a},{b},{gap(d, a, b)}\n"


def ranks():
    """Elimination and exhaustive signs on scalar maps and all ordered dyads."""
    yield "k,bits,rank,kernel_size,sum_field,sum_outer\r\n"
    for k in range(1, 5):
        n = 1 << k
        full = c.field(k)
        all_dyads = [c.dyad(k, u, v) for u, v in product(range(n), repeat=2)]
        c.check(c.closed(set(full)) and all(c.rank(k, x) == k for x in full[1:]), "field")
        c.check(len(set(all_dyads)) == (n-1)**2+1, "rectangle count")
        ratios = set()
        for a in range(1 << (k*k)):
            r = c.rank(k, a)
            nullity_size = n >> r
            # These two diagnostic sums use the ordinary bit pairing on rows.
            f = n - 2*c.changes(full, a)
            outer = n*n - 2*c.changes(all_dyads, a)
            c.check(outer == n*nullity_size and f in (0, n), f"character sum at {a}")
            c.check(n*(n-f) <= 2*(n*n-outer), f"field comparison at {a}")
            if r:
                ratios.add(Q(n-nullity_size, n*r))
            yield f"{k},{a},{r},{nullity_size},{f},{outer}\r\n"
        c.check(max(ratios)/min(ratios) == Q(k*n, 2*(n-1)), "finite distortion")


def graphs():
    yield "k,A,B,common\n"
    for k in range(1, 4):
        words = [{(x, c.apply(k, a, x)) for x in range(1 << k)}
                 for a in range(1 << (k*k))]
        for a, u in enumerate(words):
            for b, v in enumerate(words):
                common = len(u & v)
                c.check(common == 1 << (k - c.rank(k, a ^ b)), "graph intersection")
                yield f"{k},{a},{b},{common}\n"


def probes():
    """Enumerate changing signs on the projections, including zero frequency."""
    yield "k,frequency,trace,changes\n"
    for k in range(1, 5):
        n = 1 << k
        masks = [c.transpose(k, p) for p in c.edges(k, True)]
        theta = n*(n+2)//8
        c.check(len(masks) == n*(n-1)//2, "number of projections")
        for a in range(1 << (k*k)):
            t = c.parity(c.identity(k) & a)
            flips = c.changes(masks, a)
            c.check(flips >= theta*t, "trace-one threshold")
            if a:
                lower = n*(n+2*t)//8
                c.check(flips >= lower and (c.rank(k, a) != 1 or flips == lower),
                        "nonzero frequency estimate")
            yield f"{k},{a},{t},{flips}\n"


def strict():
    """Read the lists in column convention. Check every row of both certificates."""
    yield "kind,bits,lower,actual\n"
    tests, signs = c.certificates()
    c.check((len(tests), len(signs)) == (35, 105), "multiplicities")
    c.check(all(c.rank(3, p) == 1 for p in tests), "non-edge in dual list")
    c.check(c.family(3, c.SHIFTS) == (Q(2), None), "strict family")
    split, edge_values = Counter(), Counter()
    ties = 0
    for b in range(512):
        h = sum(c.trace(3, b, t) for t in c.SHIFTS)
        split[h] += 1
        actual = c.changes(tests, b)
        c.check(actual >= 6*h, f"dual failure at frequency {b}")
        ties += actual == 6*h
        yield f"frequency,{b},{6*h},{actual}\n"
    c.check(split == {0: 128, 2: 384} and ties == 43, "dual histogram")
    for x in c.edges(3):
        count = c.changes(signs, x)
        edge_values[count] += 1
        yield f"edge,{x},0,{count}\n"
    c.check(edge_values == {32: 21, 36: 28}, "short votes")
    for t in c.SHIFTS:
        count = c.changes(signs, t)
        c.check(count == 70 and Q(count, max(edge_values)) == Q(35, 18), "long votes")
        yield f"partner,{t},70,{count}\n"


def four():
    """Verify the four weight rows on all frequencies and all short steps."""
    yield "bits,h,l,slack_mean,slack_minimum,slack_trial,map_mean,map_minimum\n"
    shorts = set(c.edges(4))
    c.check(len(shorts) == 225 and c.family(4, c.FOUR_SHIFTS) == (Q(30, 13), None),
            "first shift family")
    c.check(c.family(4, (c.identity(4), *c.FOUR_OTHERS))[0] == Q(30,13) and
            all(c.compose(4,a,b)==c.identity(4) for a,b in (c.FOUR_OTHERS, c.FOUR_OTHERS[::-1])),
            "reciprocal family")
    trial_failures = set()
    cap1 = cap2 = tight1 = tight2 = 0
    for a in range(65536):
        result = c.four_values(a)
        h,l,m,n,t,p,r = result
        c.check(m>=0 and n>=0 and h+l in {0,2}, f"bad upper test at {a}")
        tight1 += m == 0
        tight2 += n == 0
        if t < 0:
            c.check((h,l,t,c.rank(4,a)) == (0,2,-2,4), "unexpected shortcut failure")
            trial_failures.add(a)
        if a in shorts:
            cap1,cap2 = max(cap1,p),max(cap2,r)
        yield ",".join(map(str,(a,*result)))+"\n"
    c.check((cap1,cap2,tight1,tight2)==(96,696,181,183), "maxima or tight counts")
    c.check(trial_failures==set(c.FOUR_OTHERS), "wrong failure set")
    partners = [c.four_values(a)[-2:] for a in c.FOUR_SHIFTS]
    c.check(partners==[(240,1590),(210,1590),(210,1590)], "partner lengths")
    mu = Q(sum(p for p,_ in partners),3*cap1)
    guarantee = Q(min(r for _,r in partners),cap2)
    c.check(mu==Q(55,24) and guarantee==Q(265,116) and mu-guarantee==Q(5,696), "gap")


TABLES = {"grid": grid, "ranks": ranks, "graphs": graphs, "probes": probes, "strict": strict, "four": four}


def run_table(name, rust=None):
    data = "".join(TABLES[name]()).encode("ascii")
    if rust:
        other = subprocess.run([str(rust), name], check=True, capture_output=True).stdout
        if other != data:
            position = next((i for i, (a, b) in enumerate(zip(data, other)) if a != b),
                            min(len(data), len(other)))
            raise ValueError(f"{name} streams differ at byte {position}")
    digest = sha256(data).hexdigest()
    c.check(digest == DIGESTS[name], f"unexpected {name} digest {digest}")
    print(name, len(data.splitlines())-1, "rows", digest,
          "Python and Rust byte match" if rust else "Python digest match")


def summary(k, t):
    bound, masks, beta = c.sharp(k, [t])
    counts = Counter(c.changes(masks, x) for x in c.edges(k))
    c.check(max(counts) == beta and Q(c.changes(masks, t), beta) == bound, "sharpness")
    labels = 1 << (k*k)
    print(f"k={k} shift={t} bases={labels} pairs={labels//2} tests={len(masks)} beta={beta}")
    print("short squared lengths and counts",
          ", ".join(f"{Q(val,beta)} x {n}" for val, n in sorted(counts.items())))
    print("matching squared length", bound)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action")
    m = sub.add_parser("match", help="prescribe a full-rank shift")
    m.add_argument("k", type=int, choices=range(1, 5))
    m.add_argument("shift", type=int)
    plane = sub.add_parser("plane", help="test a pair of signed axes")
    plane.add_argument("squared", nargs=5, help="radius squared, then both pairs")
    sub.add_parser("four", help="separate the mean and guaranteed values at order four")
    sub.add_parser("strict", help="check the two lists at order three")
    scale = sub.add_parser("scale", help="least k with rank-one steps below tau")
    scale.add_argument("radius")
    scale.add_argument("tau")
    compare = sub.add_parser("compare", help="compare all six streams to compiled Rust")
    compare.add_argument("rust", type=Path)
    opts = parser.parse_args()
    try:
        if opts.action == "match":
            summary(opts.k, opts.shift)
        elif opts.action == "plane":
            state, replies, residual = c.plane(*opts.squared)
            print("readings", *replies, "decision", state,
                  "squared residual", residual if residual is not None else "unavailable")
        elif opts.action == "scale":
            print("first certified order", c.threshold(opts.radius, opts.tau))
        elif opts.action == "four":
            run_table("four")
            print("mean 55/24, guarantee 265/116, gap 5/696")
            print("failed trial at columns [6,12,11,5] and [7,14,15,13], 30 < 32")
            print("changed shifts on the same cards, both 30/13")
        elif opts.action == "strict":
            run_table("strict")
            print("cap 36, matched votes 70, optimum 35/18 < 2")
        else:
            for name in TABLES:
                run_table(name, opts.rust.resolve() if opts.action == "compare" else None)
            for k in range(1, 5):
                summary(k, c.identity(k))
    except (ValueError, OSError, ZeroDivisionError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
