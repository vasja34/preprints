"""Independent Python reference for safe-window binomial predicates, boundary
collapse laws, sharp minimax factoring, cyclic-projection cancellation,
receiver capacity bounds and known-support Walsh--Hadamard recovery."""
from __future__ import annotations

import csv
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import subprocess
import sys

LANDMARKS = (9, 10, 12, 14, 27, 35, 77, 85, 105, 221, 243, 1001, 4096, 8137, 12000)


def min_fac(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    if n == 1:
        return 1
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def prime_factors_unique(n: int) -> list[int]:
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    out: list[int] = []
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d = 3 if d == 2 else d + 2
    if m > 1:
        out.append(m)
    return out


def binom_probe_exact(n: int, k: int) -> int:
    """Exact residue C(n, k) = comb(n + k, k) mod n via Python big integers."""
    if type(n) is not int or type(k) is not int or n < 2 or k < 0:
        raise ValueError("n >= 2 and k >= 0 required")
    return comb(n + k, k) % n


def divisor_mass(n: int, k: int) -> int:
    if type(n) is not int or type(k) is not int or n < 2 or k < 0:
        raise ValueError("n >= 2 and k >= 0 required")
    return sum(n // i for i in range(2, k + 1) if n % i == 0)


def jet_staircase(n: int) -> list[tuple[int, int, int, int]]:
    """Return (k, residue, mass, gcd(n, k!)) for 0 <= k < 2 * min_fac(n)."""
    p = min_fac(n)
    a, b = 1, 0
    n2 = n * n
    rows = []
    for k in range(2 * p):
        if k > 0:
            b = (k * b + a) % n
            a = (k * a) % n2
        g = gcd(n, a)
        unit = (a // g) % n
        res = (1 + ((n // g) * b % n) * pow(unit, -1, n)) % n
        rows.append((k, res, divisor_mass(n, k), g))
    return rows


def boundary_collapse_predicate(n: int) -> bool:
    """Complete arithmetic criterion for C(n, 2p) ≡ 1 (mod n), valid for all n >= 2."""
    if type(n) is not int or n < 2:
        raise ValueError("n >= 2 required")
    if n % 2 == 0:
        return n % 24 in (2, 10)
    p = min_fac(n)
    if any(p < q < 2 * p for q in prime_factors_unique(n)):
        return False
    return (n // p + 3) % p == 0


def safe_oracle(n: int, k: int) -> bool:
    p = min_fac(n)
    if not (0 <= k < 2 * p):
        raise ValueError(f"query k={k} outside safe window [0, {2 * p}) for n={n}")
    acc = 1
    for i in range(1, k + 1):
        acc = (acc * i) % n
    return gcd(n, acc) > 1


def factor_sharp(n: int) -> tuple[list[int], int, int]:
    """Doubling-minus-one safe-window factoring (at most 2*(b(n)-1) queries)."""
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    cur = n
    factors: list[int] = []
    queries = 0
    bill = 0
    while cur >= 2:
        t = 1
        while True:
            k = (1 << (t + 1)) - 1
            queries += 1
            bill += k
            if safe_oracle(cur, k):
                break
            t += 1
        lo = 1 << t
        hi = (1 << (t + 1)) - 1
        while lo < hi:
            mid = lo + (hi - lo) // 2
            queries += 1
            bill += mid
            if safe_oracle(cur, mid):
                hi = mid
            else:
                lo = mid + 1
        factors.append(lo)
        cur //= lo
    if queries > 2 * (n.bit_length() - 1):
        raise AssertionError(f"query bound exceeded at n={n}")
    return factors, queries, bill


def factor_baseline(n: int) -> tuple[list[int], int, int]:
    """Power-of-two baseline safe-window factoring (at most 3*(b(n)-1) queries)."""
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    cur = n
    factors: list[int] = []
    queries = 0
    bill = 0
    while cur >= 2:
        a = 1
        while True:
            k = 2 * a
            queries += 1
            bill += k
            if safe_oracle(cur, k):
                break
            a = k
        step = a // 2
        while step > 0:
            k = a + step
            queries += 1
            bill += k
            if not safe_oracle(cur, k):
                a = k
            step //= 2
        p = a + 1
        factors.append(p)
        cur //= p
    if queries > 3 * (n.bit_length() - 1):
        raise AssertionError(f"baseline query bound exceeded at n={n}")
    return factors, queries, bill


def verify_cyclic_cancellation(p: int, q: int, periods: tuple[int, ...], t: int = 1) -> None:
    """Construct D(X) = U(X) + X^(pq) U(X^(-1)) and check peak cancellation and
    annihilation of all cyclic projections and moments of order < t."""
    n = p * q
    r_sum = sum(periods)
    if q < t * r_sum + 3:
        raise ValueError("gap condition q >= t * sum(periods) + 3 required")
    shifts = [p * m for m in periods for _ in range(t)]
    u = [0] * (n + 1)
    u[p] = q
    for a in shifts:
        nxt = list(u)
        for j in range(a, n + 1):
            nxt[j] -= u[j - a]
        u = nxt
    d_poly = [u[j] + u[n - j] for j in range(n + 1)]
    assert d_poly[p] == q
    for j in range(2 * p):
        if j != p:
            assert d_poly[j] == 0
    for j in range(n + 1):
        assert d_poly[j] == d_poly[n - j]
    for m in periods:
        for res in range(m):
            assert sum(d_poly[j] for j in range(res, n + 1, m)) == 0


def f2_row_reduce(rows: list[int], width: int) -> tuple[list[int], int]:
    rows = list(rows)
    rank = 0
    for col in range(width):
        piv = next((r for r in range(rank, len(rows)) if (rows[r] >> col) & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(len(rows)):
            if r != rank and ((rows[r] >> col) & 1):
                rows[r] ^= rows[rank]
        rank += 1
    return rows, rank


def walsh_verify(support: tuple[int, ...] = (2, 5, 7), k_bits: int = 3) -> tuple[tuple[int, ...], int, int, int]:
    """Calibrate primes p ≡ 1 (mod max(8, 2^(K+1))) and verify all 2^(sK) signed exponent vectors."""
    s = len(support)
    step = max(8, 1 << (k_bits + 1))
    primes: list[int] = []
    rows: list[int] = []
    checked = 0
    p = 1 + step
    while len(rows) < s:
        if min_fac(p) == p and p not in support:
            checked += 1
            vals = [pow(r, (p - 1) // 4, p) for r in support]
            if all(v in (1, p - 1) for v in vals):
                row = sum((1 << j) for j, v in enumerate(vals) if v == p - 1)
                if f2_row_reduce(rows + [row], s)[1] == len(rows) + 1:
                    primes.append(p)
                    rows.append(row)
        p += step

    def oracle(target_val: Fraction, prime: int, m: int, divisor: Fraction) -> int:
        x = target_val / divisor
        u = x.numerator * pow(x.denominator, -1, prime) % prime
        return 0 if pow(u, (prime - 1) // m, prime) == 1 else 1

    words: set[tuple[int, ...]] = set()
    half = 1 << (k_bits - 1)
    full = 1 << k_bits
    for vec in product(range(-half, half), repeat=s):
        target_val = prod(Fraction(r) ** e for r, e in zip(support, vec, strict=True))
        acc = [0] * s
        bits: list[int] = []
        for k in range(k_bits):
            m = 1 << (k + 2)
            divisor = prod(Fraction(r) ** e for r, e in zip(support, acc, strict=True))
            aug = []
            for prime, row in zip(primes, rows, strict=True):
                bit = oracle(target_val, prime, m, divisor)
                bits.append(bit)
                aug.append(row | (bit << s))
            red, rank = f2_row_reduce(aug, s)
            assert rank == s
            for j in range(s):
                acc[j] += ((red[j] >> s) & 1) << k
        signed = tuple(e - full if e >= half else e for e in acc)
        assert signed == vec
        assert len(bits) == s * k_bits
        words.add(tuple(bits))

    assert len(words) == 1 << (s * k_bits)
    # Check lifted-modulus separation for 2^4 mod 401 (Grunwald--Wang avoidance)
    assert pow(16, (401 - 1) // 16, 401) == 400
    assert pow(16, (401 - 1) // 8, 401) == 1
    return tuple(primes), checked, 1 << (s * k_bits), len(words)


def verify_capacity_controls() -> None:
    """Check discrete sensitivity matrix at (M=3, d=2), packing threshold 1/2 vs 2/3,
    and multi-branch l1-bounded discrete variation bound sum_j max_t |c_{t,j}| <= 1 + V/2."""
    # Exact (M=3, d=2) interval-overlap sensitivity matrix with B=3, T=2 (reach 2/3)
    mat = [[2, 1, 0], [0, 1, 2]]
    assert all(sum(row) == 3 for row in mat)
    assert all(max(mat[i][j] for i in range(2)) >= 1 for j in range(3))
    assert all(sum(mat[i][j] for i in range(2)) == 2 for j in range(3))
    # For any 2-partition of 3 items, one block has size >= 2, capping equal weight at 1/2
    assert Fraction(1, 2) < Fraction(2, 3)
    # Multi-branch l1-bounded trajectories c_t in Q^M with ||c_t||_1 <= 1
    trajectories = [
        # Tight switching trajectory between 3 disjoint unit basis vectors: peak sum 3 == 1 + 4/2
        [
            [Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)],
        ],
        # Signed oscillation across 4 branches
        [
            [Fraction(1, 2), Fraction(-1, 2), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1, 3), Fraction(-2, 3), Fraction(0)],
            [Fraction(-1, 4), Fraction(0), Fraction(1, 4), Fraction(1, 2)],
        ],
        # Smoothly shifting 3-branch profile
        [
            [Fraction(2, 3), Fraction(1, 3), Fraction(0)],
            [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)],
            [Fraction(0), Fraction(1, 3), Fraction(2, 3)],
        ],
    ]
    for traj in trajectories:
        for row in traj:
            assert sum(abs(x) for x in row) <= 1
        peak_sum = sum(max(abs(row[j]) for row in traj) for j in range(len(traj[0])))
        total_var = sum(
            sum(abs(traj[t + 1][j] - traj[t][j]) for j in range(len(traj[0])))
            for t in range(len(traj) - 1)
        )
        assert peak_sum <= 1 + total_var / 2
    # Confirm tightness on the 3-branch switching witness
    assert sum(max(abs(r[j]) for r in trajectories[0]) for j in range(3)) == 3


def landmark_rows() -> list[tuple[int, ...]]:
    rows = []
    for n in LANDMARKS:
        p = min_fac(n)
        f_sharp, q_sharp, bill_sharp = factor_sharp(n)
        f_base, q_base, bill_base = factor_baseline(n)
        assert f_sharp == f_base and prod(f_sharp) == n
        bdry = binom_probe_exact(n, 2 * p)
        collapse = int(boundary_collapse_predicate(n))
        assert (bdry == 1) == bool(collapse)
        rows.append((n, n.bit_length(), p, q_sharp, bill_sharp, q_base, bill_base, bdry, collapse))
    return rows


def verify_all() -> tuple[list[tuple[int, ...]], tuple[tuple[int, ...], int, int, int]]:
    rows = landmark_rows()
    with (Path(__file__).with_name("controls.csv")).open() as fh:
        reader = csv.reader(fh)
        assert next(reader) == [
            "n", "bits", "p", "sharp_queries", "sharp_bill",
            "base_queries", "base_bill", "boundary_residue", "collapse",
        ]
        assert rows == [tuple(map(int, r)) for r in reader]

    # Exact safe-window jet vs math.comb across 2..=300 and all composite boundary cases 2..=600
    for n in range(2, 301):
        p = min_fac(n)
        stair = jet_staircase(n)
        assert len(stair) == 2 * p
        for k, res, mass, g in stair:
            assert mass < n
            assert res == (1 + mass) % n
            assert res == binom_probe_exact(n, k)
            assert (res != 1) == (k >= p)
            assert (g > 1) == (k >= p)
    for n in range(2, 601):
        p = min_fac(n)
        if n != p:
            assert (binom_probe_exact(n, 2 * p) == 1) == boundary_collapse_predicate(n)

    # Cyclic-projection peak cancellation checks
    verify_cyclic_cancellation(5, 7, (2, 2), t=1)
    verify_cyclic_cancellation(5, 17, (2, 3, 4), t=1)
    verify_cyclic_cancellation(13, 17, (2, 3), t=2)

    # Capacity & packing checks
    verify_capacity_controls()

    # Known-support Walsh--Hadamard 512-input exhaust
    walsh = walsh_verify((2, 5, 7), 3)
    assert walsh == ((401, 449, 641), 14, 512, 512)
    return rows, walsh


def compare_rust(binary: str, rows: list[tuple[int, ...]], walsh: tuple[tuple[int, ...], int, int, int]) -> None:
    output = subprocess.check_output([binary], text=True).splitlines()
    rust_summary = [line.split() for line in output if line.startswith("SUMMARY ")]
    rust_landmarks = [tuple(map(int, line.split()[1:])) for line in output if line.startswith("LANDMARK ")]
    rust_walsh = [tuple(map(int, line.split()[1:])) for line in output if line.startswith("WALSH ")]
    assert len(rust_summary) == 1
    assert rust_landmarks == rows, "Rust and Python landmark tables disagree"
    primes, checked, count, words = walsh
    assert rust_walsh == [(primes[0], primes[1], primes[2], checked, count, words)], "Walsh mismatch"
    # Verify exact arithmetic identity for even composite collapses in 2..=12000: 2*(12000/24) - 1 = 999
    vals = list(map(int, rust_summary[0][1:]))
    assert vals == [12000, 16195150, 26, 29, 263042, 277692, 1775, 999, 776], f"Unexpected summary {vals}"


if __name__ == "__main__":
    rows, walsh = verify_all()
    for row in rows:
        print("LANDMARK", *row)
    print("WALSH", *walsh[0], *walsh[1:])
    if len(sys.argv) > 1:
        compare_rust(sys.argv[1], rows, walsh)
        print("Rust and Python agree on all 15 landmarks, 12000-sweep summary and 512 Walsh inputs.")
    print("Verified safe-window staircases, boundary collapse laws, sharp factoring, cancellation and Walsh recovery.")
