"""Independent exact calculations on the uniform selector experiments."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import os
import subprocess


CASES = ((2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (4, 1))


def radix(digits, base):
    value = 0
    for x in digits:
        value = value*base + x
    return value


def decode(x, base, n):
    if base < 1 or n < 0 or not 0 <= x < base**n:
        raise ValueError("Out of range.")
    a = []
    for _ in range(n):
        x, v = divmod(x, base)
        a.append(v)
    return tuple(reversed(a))


def unpack(card, b, m):
    if (b, m) not in CASES:
        raise ValueError("Select a listed experiment.")
    q = b**m
    h = q**(b-1)//b
    x, y = divmod(card, b*h)
    j, r = divmod(y, h)
    return decode(x, q, b), j, r


def reports(card, b, m):
    x, j, r = unpack(card, b, m)
    return x, (j, x[j], r)


def swap(card, b, m):
    """Exchange (delta, S) with (selected residue, spare word)."""
    letters, j, r = unpack(card, b, m)
    q = b**m
    h = q**(b-1)//b
    d = q//b
    z = [x//b for x in letters]
    e = [x%b for x in letters]
    offsets = [(t-e[0]) % b for t in e]
    new_r = radix(z[:j]+z[j+1:], d)*b**(b-2) + radix(offsets[2:], b)
    coarse, low = divmod(r, b**(b-2))
    new_z = list(decode(coarse, d, b-1))
    new_z.insert(j, z[j])
    new_offsets = (0, e[j], *decode(low, b, b-2))
    base = (offsets[1]-new_offsets[j]) % b
    transformed = [u*b + (base+v)%b for u, v in zip(new_z, new_offsets, strict=True)]
    return (radix(transformed,q)*b+j)*h + new_r


def factor(letters, b):
    return (tuple(x//b for x in letters), tuple((x-letters[0])%b for x in letters[1:]))


def counts(b, m):
    """Check conditional independence by equal multiplicities inside each fibre."""
    if (b, m) not in CASES:
        raise ValueError("Unlisted alphabet.")
    q = b**m
    joint = defaultdict(Counter)
    for card in range(q**(2*b-1)):
        new = swap(card,b,m)
        assert swap(new,b,m)==card
        x, y = reports(card,b,m)
        _, yy = reports(new,b,m)
        assert y[0]==yy[0]
        g = factor(x,b)
        joint[g][(x,yy)] += 1
    assert len(joint)==q**b//b
    for group in joint.values():
        assert len({x for x,_ in group})==len({y for _,y in group})==b
        assert len(group)==b*b and set(group.values())=={q**(b-1)//b}
    return len(joint)


@cache
def masks():
    """Balance on each possible set of four neighbours, ignoring formula counts."""
    xy, yx = defaultdict(set),defaultdict(set)
    for card in range(64):
        (a,c),(j,z,r) = reports(card,2,2)
        x,y = 4*a+c, (j*4+z)*2+r
        xy[x].add(y)
        yx[y].add(x)
    def valid(graph):
        rows=[sum(1<<i for i in adj) for adj in graph.values()]
        return tuple(v for v in range(1<<16) if v.bit_count()==8 and
                     all((v&r).bit_count()==2 for r in rows))
    return valid(yx),valid(xy)


def grid(x):
    t = max(abs(sum(x[i:])) for i in range(len(x)))
    return t, sum(map(abs,x))


def controls():
    rows = []
    for b,m in CASES:
        for card in range((b**m)**(2*b-1)):
            rows.append(f"word {b} {m} {card} {swap(card,b,m)}")
    for key,seq in zip("XY",masks()):
        rows.extend(f"mask {key} {v}" for v in seq)
    for x in product(range(-2,3), repeat=4):
        rows.append("grid "+" ".join(map(str, (*x,*grid(x)))))
    return rows


if __name__ == "__main__":
    rows = controls()
    assert len(rows) == 114097
    assert 59**472*4**27 < 64**472
    assert list(map(len, masks())) == [90, 258]
    print("The two first reports admit 45 and 129 unordered balanced partitions.")
    if target := os.environ.get("CARGO_TARGET_DIR"):
        executable = Path(target)/"release"/"internal-ranks-controls"
        other = subprocess.check_output([executable],text=True).splitlines()
        assert len(rows)==len(other), (len(rows),len(other))
        for line, pair in enumerate(zip(rows,other),1):
            assert pair[0]==pair[1], (line,pair)
        print("Digit exchange and chart inversion agree on 114097 exact records.")
    else:
        print("The offline verification script adds the independent Rust calculation.")
