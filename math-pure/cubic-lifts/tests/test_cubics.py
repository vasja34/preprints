"""Exact controls for the direction criterion, masks, recovery and losses."""
from collections import Counter
from functools import reduce
from itertools import product
from operator import xor
import os
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src/python"))
import census
from profiles import affine, histogram, rank_failures, remainder
import tomography as model


def full_models(p, a, b, e=2):
    q = p**e
    return {(A, B): affine(q, A, B) for A in range(a, q, p) for B in range(b, q, p)}


def ordered(p, a, b):
    contacts = census.slopes(p, a, b, *census.tables(p))
    return sorted((right, left, m) for m, points in contacts.items() if m
                  for left in points for right in points if left < right
                  and (3*left-m*m) % p and (3*right-m*m) % p)


@pytest.mark.parametrize("p", [5, 7])
def test_every_primitive_class_at_two(p):
    q = p*p
    total = 0
    for a, b in product(range(p), repeat=2):
        if not (4*a**3+27*b*b) % p:
            continue
        curves = full_models(p, a, b)
        reduced = affine(p, a, b)
        for u, v in [(-m, 1) for m in range(q)]+[(1, p*j) for j in range(p)]:
            xs = {x for x, y in reduced if (v*(3*x*x+a)+2*u*y) % p == 0}
            profiles, exact = Counter(), Counter()
            for curve, points in curves.items():
                counts = histogram(q, points, u, v)
                vector = remainder(p, counts)
                profiles[counts] += 1
                exact[vector] += 1
                if len(xs) >= 2 and v == 1:
                    assert model.decode(p, 2, a, b, -u, vector)[0] == curve
                total += 1
            assert (len(exact) == q) == (len(xs) >= 2)
            if len(xs) < 2:
                assert min(profiles.values()) >= p
            if v == 0:
                assert len(profiles) == len(exact)
                assert set(profiles.values()) == {p**(2-min(2, len(xs)))}
    assert total == p*(p-1)*q*(q+p)


def test_first_repeat_and_lexicographic_order():
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        for a, b in product(range(p), repeat=2):
            if (4*a**3+27*b*b) % p:
                acceptable = ordered(p, a, b)
                if acceptable:
                    m = model.choose(p, a, b)
                    P, Q = model.marks(p, a, b, m)
                    assert (Q.x, P.x, m) == acceptable[0]
                else:
                    with pytest.raises(model.NoPair):
                        model.choose(p, a, b)
    assert ordered(41, 1, 1)[:3] == [(6, 3, 13), (6, 3, 28), (9, 7, 1)]
    assert {m for _, _, m in ordered(43, 20, 40)} == {15, 28}


@pytest.mark.parametrize(("e", "A", "B", "labels", "heights", "rows"), [
    (2, 11, 16, (0, 4), (21, 3), [[1, 1, 1, 1, 6], [6, 1, 1, 1, 1]]),
    (3, 31, 61, (8, 7), (106, 78), [[11, 1, 1, 11, 6], [1, 1, 11, 6, 11]]),
])
def test_omitted_and_odd(e, A, B, labels, heights, rows):
    counts = histogram(5**e, affine(5**e, A, B), -1, 1)
    data = remainder(5, counts)
    candidate, _, words, restored, history = model.decode(5, e, 1, 1, 1, data)
    assert (candidate, words, restored) == ((A, B), labels, heights)
    assert len(history) == e-1
    h = 5**(e-1)
    for t, row in zip(heights, rows, strict=True):
        assert list(counts[t % h::h]) == row
        assert list(data[t % h::h])+[0] == [z-row[-1] for z in row]
        if e == 3:
            assert sum(row) == 5*counts[t] and counts[t] != max(row)


@pytest.mark.parametrize(("A", "B", "data", "words", "residuals", "rhs"), [
    (1, 1, (350, 158), (32, 43), (0, 0), (0, 0)),
    (42, 83, (145, 814), (43, 59), (9, 30), (5, 8)),
])
def test_occupied(A, B, data, words, residuals, rhs):
    points = affine(1681, A, B)
    counts = histogram(1681, points, -13, 1)
    vector = remainder(41, counts)
    assert {i: n for i, n in enumerate(vector) if n} == dict.fromkeys(data, 41)
    candidate, marks, record, restored, history = model.decode(41, 2, 1, 1, 13, vector)
    assert (candidate, record, restored) == ((A, B), words, data)
    assert history[0][:2] == (residuals, rhs)
    assert marks == (model.Mark(3, 20, 22, 4), model.Mark(6, 31, 35, 13))
    for mark, t in zip(marks, restored, strict=True):
        local = [(x, y) for x, y in points if (x % 41, y % 41) == (mark.x, mark.y)]
        assert len(local) == 41 and {(y-13*x) % 1681 for x, y in local} == {t}
        assert all(counts[r] == 1+41*(r == t) for r in range(mark.base, 1681, 41))
    assert not any(remainder(41, histogram(1681, points, 1, 0)))


@pytest.mark.parametrize(("p", "e"), [(5, 2), (5, 3), (5, 4), (7, 3), (11, 3), (41, 3), (43, 2)])
def test_binary_labels(p, e):
    labels = set()
    for i in range(p**(e-2)):
        block = [model.label(p, e, i, j) for j in range(p)]
        assert reduce(xor, block) == 0
        for j, word in enumerate(block):
            assert model.read_label(p, e, 1, word) == 1+p*i+p**(e-1)*j
            labels.add(word)
    assert len(labels) == p**(e-1)
    cost = 2*(model.width(p)+model.width(p**(e-2)))
    assert 0 <= cost - model.width(p**(2*e-2)) <= 3


def correlation(n):
    return tuple(sum(n[i]*n[(i+j) % len(n)] for i in range(len(n))) for j in range(len(n)))


@pytest.mark.parametrize("e", (2, 3))
def test_exact_magnitude_partition(e):
    p, q = 5, 5**e
    partition = {}
    frequency = Counter()
    for c, points in full_models(p, 2, 1, e).items():
        n = histogram(q, points, -1, 1)
        key = remainder(p, correlation(n))
        _, _, _, (s, t), _ = model.decode(p, e, 2, 1, 1, remainder(p, n))
        assert partition.setdefault(key, (s-t) % q) == (s-t) % q
        frequency[key] += 1
    assert len(partition) == len(set(partition.values())) == q//p
    assert set(frequency.values()) == {q//p}


def test_four_contacts_and_zeros():
    diffs, rho = [], []
    for A, B in ((3, 20), (8, 0)):
        points = affine(25, A, B)
        n = histogram(25, points, 0, 1)
        T, U = (next(t for t in range(r, 25, 5) if n[t] == 6) for r in (2, 1))
        diffs.append((T-U) % 25)
        v = correlation(n)
        rho.append((v[1], v[6]))
    assert diffs == [6, 6] and rho == [(65, 140), (65, 115)]
    for b, row in ((1, [2, 0, 2, 2, 2]), (4, [2, 2, 2, 2, 0])):
        n = histogram(25, affine(25, 1, b), 1, 0)
        assert list(n) == row*5 and not any(remainder(5, n))
    assert rank_failures() == 3


@pytest.mark.parametrize(("p","e","a","b"), [(9,2,1,1), (3,2,1,1), (5,1,1,1), (5,2,5,1),
                                               (41,2,0,0), (41,2,1,True)])
def test_invalid_contract(p, e, a, b):
    with pytest.raises(ValueError):
        model.validate(p, e, a, b)


def test_corrupted_input_and_refusal():
    data = list(model.observe(41, 2, 42, 83, 13))
    args = 41, 2, 1, 1, 13
    for corrupt in ([], data[:-1], [0.0]+data[1:], [0]*1640, [True]+data[1:]):
        with pytest.raises(model.Inconsistent):
            model.decode(*args, corrupt)
    data[0] += 2
    with pytest.raises(model.Inconsistent, match="Forward"):
        model.decode(*args, data)
    with pytest.raises(model.NoPair):
        model.decode(37, 2, 0, 9, 1, [0]*1332)
    with pytest.raises(model.Inconsistent, match="Unused"):
        model.read_label(5, 2, 1, 3)


def test_bad_certificate_rejected():
    g, index, words = census.read_words()[41]
    for pos, value in [(2, 0), (2, words[2] | (1 << 90)), (0, 1)]:
        bad = list(words)
        bad[pos] = value
        with pytest.raises(ArithmeticError):
            census.inspect(41, g, index, bad)
    with pytest.raises(ArithmeticError):
        census.inspect(41, g, index ^ 1, words)


def test_extension_and_many_digits():
    for p, e, a, b in ((5, 5, 1, 1), (7, 5, 0, 3), (11, 4, 0, 1), (41, 3, 1, 1), (503, 2, 1, 1)):
        m = model.choose(p, a, b)+p*(p-1)
        A, B = p**e-p+a, p**e-3*p+b
        vector = remainder(p, histogram(p**e, affine(p**e, A, B), -m, 1))
        assert model.decode(p, e, a, b, m, vector)[0] == (A, B)


def test_executables():
    def run(*args):
        return subprocess.run([sys.executable, "-IB", str(ROOT/"src/python/practice.py"), *args],
                              capture_output=True, text=True)
    ok = run("41", "2", "1", "1", "auto", "145=41", "814=41")
    assert ok.returncode == 0 and "Coefficients (42, 83)" in ok.stdout
    assert run("37", "2", "0", "9", "auto").returncode == 3
    for terms in (["1=2","1=4"], ["x=1"], ["1640=4"], ["-1=4"], ["145=41", "814=41", "0=2"]):
        bad = run("41", "2", "1", "1", "13", *terms)
        assert bad.returncode == 4 and "Inconsistent" in bad.stderr and not bad.stdout
    binary = Path(os.environ["CARGO_TARGET_DIR"])/"release/cubic-lifts-controls"
    bad = subprocess.run([binary, "other"], capture_output=True, text=True)
    assert bad.returncode == 2 and not bad.stdout and "Choose" in bad.stderr
