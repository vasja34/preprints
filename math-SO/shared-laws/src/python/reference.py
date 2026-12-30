"""Construct witnesses with signed tallies and replay the seven tables."""
import argparse
from functools import cache
from math import lcm
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import arity
import laws


def blocks(h):
    if h <= 0:
        raise ValueError("Use a positive target.")
    for p in range(2, h + 1):
        if h == 1:
            break
        k = 0
        while h % p == 0:
            h //= p
            k += 1
        if k:
            yield p, k


def exclude(h, d):
    """None iff h divides |d|. Return one working disjunct otherwise."""
    if d == 0:
        raise ValueError("The neutral coefficient is excluded.")
    for p, k in blocks(h):
        if d % (p ** k) == 0:
            continue
        m = abs(d)
        while m % p == 0:
            m //= p
        t = next(t for t in range(0, p*m, p) if laws.value(p, t) % m == 0)
        x, remainder = divmod(laws.value(p, t)**k, p**(2*k+1))
        assert not remainder and x % d == 0
        laws.actual(p, k, d, t, x)
        return dict(p=p, k=k, labels=laws.labels(p), t=t, x=x,
                    X=x//d, Y=t*(x//d))
    return None


def sample_price(yes, no):
    """Minimum product occurrences. None denotes inconsistent partial data."""
    yes, no = set(yes), set(no)
    if any(x < 1 for x in yes | no):
        raise ValueError("Use positive lengths.")
    if any(y % n == 0 for y in yes for n in no):
        return None
    if not (yes and no):
        return 0

    @cache
    def solve(rest):
        if not rest:
            return 0
        best = len(rest)
        for bits in range(1, 1 << len(rest), 2):
            common = lcm(*(x for j,x in enumerate(rest) if bits >> j & 1))
            if any(common % n == 0 for n in no):
                continue
            smaller = tuple(x for j,x in enumerate(rest) if not (bits >> j & 1))
            best = min(best, 1 + solve(smaller))
        return best
    return solve(tuple(sorted(yes)))


def transfer(source, target):
    """First unserved index per row in the paper's order. None means covered."""
    s, t = sorted(set(source)), sorted(set(target))
    if not s or not t or min(s+t) < 1:
        raise ValueError("Supply nonempty classes of positive lengths.")

    def gap(a, b, up):
        return next((u for u in a if all((v % u if up else u % v)
                                         for v in b)), None)
    return gap(t,s,True), gap(t,s,False), gap(s,t,False), gap(s,t,True)


def check(native):
    if native:
        for program, tables in [('laws', 'classes local solutions profiles'),
                                ('arity', 'targets expressions contrast')]:
            exe = native.resolve() / program
            for name in tables.split():
                actual = subprocess.check_output([exe, name])
                assert actual == (laws.ROOT / (name+'.csv')).read_bytes(), name
            assert subprocess.run([exe, 'unknown'], check=False).returncode == 2
        print("All seven native tables matched byte for byte. Both unknown modes rejected.")
    laws.classes()
    laws.local()
    laws.profiles()
    arity.check()
    assert transfer([6,10],[2]) == (None,2,None,6)
    for h in range(1, 25):
        for d in range(-24, 25):
            if d:
                assert (exclude(h,d) is None) == (d % h == 0)
    assert sample_price([3,5],[2,4]) == 1
    assert sample_price([3,5],[15]) == 2
    assert sample_price([6],[3]) is None
    print("PASS signed exclusions, transfer example and partial sample costs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--native', type=Path, help="directory of release binaries")
    group.add_argument('--witness', type=int, nargs=2, metavar=('H','D'))
    args = parser.parse_args()
    if args.witness:
        print(exclude(*args.witness) or "Blocked. The target divides the coefficient.")
    else:
        check(args.native)
