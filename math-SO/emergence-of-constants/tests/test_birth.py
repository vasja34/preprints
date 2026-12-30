"""Recompute the chapter and audit the price laws in the original coordinates."""
from math import isqrt
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src/python"))
import birth
from reference import budget, window


def direct_hist(total, split):
    h = [1] + [0]*total
    # m is the larger absolute coordinate. At a split price, 2m-1 <= total.
    if split:
        for m in range(1, (total+1)//2+1):
            lo = isqrt(m*m-total-1)+1 if m*m > total else 0
            for n in range(lo, m):
                h[m*m-n*n] += 8 if n else 4
    else:
        r = isqrt(total)
        for x in range(-r, r+1):
            for y in range(-r, r+1):
                p = x*x+y*y
                if 0 < p <= total:
                    h[p] += 1
    return h


def test_chapter_table():
    raw = (ROOT / "visualizations/counts.js").read_text()
    assert raw == birth.source()
    records = json.loads(raw.removeprefix("const birthCounts = ").removesuffix(";\n"))
    assert [r[0] for r in records] == list(birth.LENGTHS)
    for k, ordinary, split in records:
        for is_split, (a, count, q) in enumerate((ordinary, split)):
            h = direct_hist(k*k, is_split)
            assert h == (birth.split_histogram(k*k) if is_split else window(0, 1, k)[3])
            b = int(count)
            assert a == sum(h) and 1 <= b <= a**k
            if k <= 12:
                assert b == budget(h, k)
            assert (q*a)**k <= b*(k*10**6)**k < ((q+1)*a)**k


def test_four_credits():
    for split, a, b2, b3 in [(False, 13, 89, 485), (True, 17, 113, 353)]:
        h = direct_hist(4, split)
        assert (sum(h), budget(h, 2), budget(h, 3)) == (a, b2, b3)


def test_square_counts():
    for r, a in [(3, 29), (10, 317), (100, 31417), (1000, 3141549)]:
        assert sum(2*isqrt(r*r-y*y)+1 for y in range(-r, r+1)) == a
        assert window(0, 1, r, False)[:3] == (a, (2*r+1)**2, 2*r*r)
