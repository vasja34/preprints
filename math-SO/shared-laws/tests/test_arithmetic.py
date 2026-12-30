"""Fresh tests independent of the tabulated samples."""
from itertools import product
from math import lcm, prod
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"src/python"))
from reference import exclude, sample_price, transfer


@pytest.mark.parametrize("h", [1, 2, 4, 8, 9, 10, 12, 25, 27, 30, 49, 60, 121])
def test_actual_equation(h):
    for d in [*range(-31,0), *range(1,32), 63, -65, 99, -121]:
        row = exclude(h, d)
        if d % h == 0:
            assert row is None
            continue
        assert row and row["X"]
        x, y = d*row["X"], d*row["Y"]
        assert x == row["x"] and y == x*row["t"]
        p, k = row["p"], row["k"]
        r, s = row["labels"]
        assert h % p**k == 0 and h % p**(k+1) != 0 and d % p**k
        left = prod(y*y-c*x*x for c in [p, r, p*r, s, p*s])**k
        assert left == p**(2*k+1)*x**(10*k+1)


def test_hand_cases():
    assert exclude(2, 3)["X"] == -75
    assert exclude(2, -3)["X"] == 75
    assert exclude(2, 7)["X"] == 2145
    assert exclude(2, 7)["Y"] == 8580
    for h,d in [(0,2),(3,0),(-3,1)]:
        with pytest.raises(ValueError):
            exclude(h,d)
    with pytest.raises(ValueError):
        transfer([], [4])
    with pytest.raises(ValueError):
        sample_price([2], [0])


def test_price_by_enumerating_marks():
    # All divisor patterns on 1..6 repeat with period 60.
    domain = set(range(1,7))
    cost = {frozenset():0, frozenset(domain):0}
    frontier = {frozenset()}
    marks = {frozenset(d for d in domain if h%d == 0) for h in range(1,lcm(*domain)+1)}
    for size in range(1,7):
        frontier = {earlier | mark for earlier in frontier for mark in marks}
        for key in frontier:
            cost.setdefault(key, size)
    for answer in product([-1,0,1], repeat=6):
        yes = {d for d in domain if answer[d-1] == 1}
        no = {d for d in domain if answer[d-1] == 0}
        best = min((v for z,v in cost.items() if yes <= z and not (no & z)), default=None)
        assert sample_price(yes,no) == best


def test_four_directions():
    # Enumerate all downward-closed yes sets on the finite domain and
    # complement them to obtain the universal truth sets there.
    domain = set(range(1,7))
    subsets = [{d for d in domain if mask >> (d-1) & 1} for mask in range(64)]
    ideals = [y for y in subsets if all(x%j for x in y for j in domain-y)]
    for source,target in product(subsets[1:],repeat=2):
        up = [domain-y for y in ideals]
        expected = [all((not (source<=y) or target<=y) if common else
                        (not source.intersection(y) or bool(target.intersection(y)))
                        for y in collection)
                    for common in (True, False) for collection in (ideals,up)]
        result = transfer(source,target)
        assert [i is None for i in result] == expected
        for row,h in enumerate(result):
            if h is None:
                continue
            tests = [lambda d:d%h!=0, lambda d:h%d!=0, lambda d:h%d==0, lambda d:d%h==0]
            quant = all if row < 2 else any
            assert quant(map(tests[row],source)) and not quant(map(tests[row],target))
