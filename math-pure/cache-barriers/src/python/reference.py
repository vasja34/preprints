"""Independent standard-library Python reference for:
Breaking Linear Cache Barriers: Nonlinear Sliding Counters, Dual Phase Filters,
and Montgomery Content for Integer Factorization in an Absolute Shtuka.

Cross-checks every numerical control against controls.csv and (when supplied on
the command line) bit-for-bit against the compiled Rust binary
`cache-barriers-controls`.
"""
from __future__ import annotations

import csv
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CONTROLS_CSV = Path(__file__).resolve().parent / "controls.csv"


def min_fac(n: int) -> int:
    if n <= 1:
        return n
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def is_prime(n: int) -> bool:
    return n >= 2 and min_fac(n) == n


def jacobi(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def gcd_prefix(n: int, k: int) -> int:
    g = n
    for i in range(1, k + 1):
        g = math.gcd(g, math.comb(n, i) % n)
    return g


def run_monotone_rebound() -> dict:
    c95_10 = math.comb(95, 10) % 85
    gp85 = [gcd_prefix(85, k) for k in (4, 5, 10, 17)]
    primes = 0
    composites = 0
    exact_all = True
    rebound_2p = 0
    for n in range(2, 257):
        g = gcd_prefix(n, math.isqrt(n))
        if is_prime(n):
            primes += 1
            if g != n:
                exact_all = False
        else:
            composites += 1
            if g == n:
                exact_all = False
            p = min_fac(n)
            if math.comb(n + 2 * p, 2 * p) % n == 1:
                rebound_2p += 1
    return {
        "c95_10_mod_85": c95_10,
        "gcd_prefix_85": gp85,
        "primes_2_to_256": primes,
        "composites_2_to_256": composites,
        "monotone_exact_all": exact_all,
        "rebound_composites_at_2p": rebound_2p,
    }


def unit_flag(n: int, x: int, k: int) -> int:
    return 1 if all(math.gcd(n, x + i) == 1 for i in range(1, k + 1)) else 0


def rank_f2(rows: list[list[int]]) -> int:
    mat = [row[:] for row in rows]
    m = len(mat)
    if m == 0:
        return 0
    cols = len(mat[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, m) if mat[i][c] == 1), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(m):
            if i != r and mat[i][c] == 1:
                for j in range(c, cols):
                    mat[i][j] ^= mat[r][j]
        r += 1
        if r == m:
            break
    return r


def run_shift_counter() -> dict:
    def shift_matrix(n: int, k: int) -> list[list[int]]:
        p = min_fac(n)
        x0 = p - 2 * k - 1
        return [[unit_flag(n, x0 + i + (k - j), k) for j in range(k + 1)] for i in range(k + 1)]

    def bad_flag(n: int, z: int) -> int:
        return 0 if math.gcd(n, z) == 1 else 1

    def bad_count(n: int, x: int, k: int) -> int:
        return sum(bad_flag(n, x + i) for i in range(1, k + 1))

    rank_77_k3 = rank_f2(shift_matrix(77, 3))
    bc_77_3 = bad_count(77, 3, 3)
    bc_77_4 = bad_count(77, 4, 3)

    matrices_tested = 0
    all_full_rank = True
    cells = 0
    mismatches = 0
    for n in range(5, 201):
        p = min_fac(n)
        if p < 5:
            continue
        max_k = min((p - 1) // 2, 12)
        for k in range(1, max_k + 1):
            if 2 * k >= p:
                continue
            matrices_tested += 1
            if rank_f2(shift_matrix(n, k)) != k + 1:
                all_full_rank = False
            c = bad_count(n, 0, k)
            for x in range(101):
                cells += 1
                if (1 if c == 0 else 0) != unit_flag(n, x, k):
                    mismatches += 1
                c = c + bad_flag(n, x + k + 1) - bad_flag(n, x + 1)
    return {
        "rank_77_k3": rank_77_k3,
        "bad_count_77_3_3": bc_77_3,
        "bad_count_77_4_3": bc_77_4,
        "matrices_tested": matrices_tested,
        "all_full_rank": all_full_rank,
        "counter_cells_checked": cells,
        "counter_mismatches": mismatches,
    }


def kempner_threshold(m: int) -> int:
    rem = m
    d = 1
    while True:
        rem //= math.gcd(rem, d)
        if rem == 1:
            return d
        d += 1


def cycle_edge_union_bruteforce(r: int) -> int:
    count = 0
    for mask in range(1 << r):
        ok = True
        for v in range(r):
            if (mask >> v) & 1:
                prev_b = (mask >> ((v - 1) % r)) & 1
                next_b = (mask >> ((v + 1) % r)) & 1
                if prev_b == 0 and next_b == 0:
                    ok = False
                    break
        if ok:
            count += 1
    return count


def cycle_edge_union_recurrence(r: int) -> int:
    if r < 3:
        return 0
    a, b, c = 5, 10, 17
    if r == 3:
        return a
    if r == 4:
        return b
    for _ in range(5, r):
        a, b, c = b, c, 2 * c + a - b
    return c


def run_newton_and_cycles() -> dict:
    brute_ok = all(
        cycle_edge_union_bruteforce(r) == cycle_edge_union_recurrence(r) for r in range(3, 21)
    )
    half_ok = all(cycle_edge_union_recurrence(r) >= (1 << (r // 2)) for r in range(3, 80))
    return {
        "kempner_256": kempner_threshold(256),
        "kempner_65536": kempner_threshold(65536),
        "kempner_19683": kempner_threshold(19683),
        "brute_matches_recurrence_3_to_20": brute_ok,
        "u_small": [cycle_edge_union_recurrence(r) for r in (3, 4, 5, 6)],
        "u_20": cycle_edge_union_recurrence(20),
        "u_79": cycle_edge_union_recurrence(79),
        "all_exceed_half_pow_3_to_79": half_ok,
    }


def trial_cell(n: int, a: int, j: int) -> int:
    four_an = 4 * a * n
    t = math.isqrt(four_an) + j
    t2 = t * t
    if t2 < four_an:
        return 1
    d = math.isqrt(t2 - four_an)
    return math.gcd(n, t + d) if d * d + four_an == t2 else 1


def fast_corridor(n: int, b: int) -> int:
    for a in range(1, b + 1):
        for j in range(0, b + 1):
            g = trial_cell(n, a, j)
            if 1 < g < n and n % g == 0:
                return g
    return 1


def run_corridor_controls() -> dict:
    primes = [x for x in range(101, 252) if is_prime(x)]
    total = 0
    hits = 0
    misses = 0
    exact = True
    for i, p in enumerate(primes):
        for q in primes[i + 1 :]:
            n = p * q
            b = n.bit_length()
            total += 1
            g = fast_corridor(n, b)
            if g > 1:
                hits += 1
                if g not in (p, q):
                    exact = False
            else:
                misses += 1
                if min_fac(n) != p:
                    exact = False
    return {
        "cell_1891_2_1": trial_cell(1891, 2, 1),
        "fast_1891_11": fast_corridor(1891, 11),
        "fast_114189877_27": fast_corridor(114_189_877, 27),
        "cells_114189877_27": 27 * 28,
        "sweep_semiprimes": total,
        "sweep_corridor_hits": hits,
        "sweep_corridor_misses": misses,
        "sweep_hybrid_all_exact": exact,
    }


def run_lost_bit_controls() -> dict:
    def sz_classes_mod32(n: int) -> list[int]:
        out = sorted({((r + pow(r, -1, 64) * (n % 64)) // 2) % 32 for r in (1, 3, 5, 7) if (r * r) % 8 == n % 8})
        return out

    c183641 = sz_classes_mod32(183_641)
    sz_183641_global = [t for t in range(429, 455) if t % 32 in c183641]
    unshifted_183641_global = [t for t in range(429, 455) if (t * t) % 16 == 183_641 % 16]
    unshifted_183641_r1 = [t for t in range(429, 455) if (t * t) % 16 == 183_641 % 16 and t % 4 == 1]
    parity_183641_r1 = [t for t in range(429, 455) if (t * t) % 128 == (183_641 + 16) % 128 and t % 4 == 1]

    c2993 = sz_classes_mod32(2993)
    sz_2993_global = [t for t in range(55, 59) if t % 32 in c2993]
    unshifted_2993_global = [t for t in range(55, 59) if (t * t) % 16 == 2993 % 16]

    primes = [x for x in range(101, 500) if is_prime(x)]
    pairs = 0
    sz_g = 0
    un_g = 0
    sz_r = 0
    un_r = 0
    parity_ok = True
    for i, p in enumerate(primes):
        for q in primes[i + 1 :]:
            if p % 8 != q % 8 or 4 * q >= 5 * p:
                continue
            n = p * q
            lo = math.isqrt(n - 1) + 1
            hi = math.isqrt(9 * n // 8)
            t_true = (p + q) // 2
            classes = sz_classes_mod32(n)
            r = p % 8
            a_r = ((r + pow(r, -1, 64) * (n % 64)) // 2) % 32
            sign_r = r % 4
            pairs += 1
            sz_g += sum(1 for t in range(lo, hi + 1) if t % 32 in classes)
            un_g += sum(1 for t in range(lo, hi + 1) if (t * t) % 16 == n % 16)
            sz_r += sum(1 for t in range(lo, hi + 1) if t % 32 == a_r)
            un_r += sum(1 for t in range(lo, hi + 1) if (t * t) % 16 == n % 16 and t % 4 == sign_r)
            if ((q - p) // 8) % 2 == 1:
                if (t_true * t_true) % 128 != (n + 16) % 128 or t_true % 4 != sign_r:
                    parity_ok = False
    return {
        "sz_183641_global": sz_183641_global,
        "unshifted_183641_global": unshifted_183641_global,
        "unshifted_183641_r1": unshifted_183641_r1,
        "parity_shifted_183641_r1": parity_183641_r1,
        "sz_2993_global": sz_2993_global,
        "unshifted_2993_global": unshifted_2993_global,
        "sweep_pairs": pairs,
        "sweep_sz_global_total": sz_g,
        "sweep_unshifted_global_total": un_g,
        "sweep_sz_fixed_root_total": sz_r,
        "sweep_unshifted_fixed_root_total": un_r,
        "sweep_parity_shifted_exact": parity_ok,
    }


def quad_mul(d: int, n: int, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    dm = d % n
    return ((x[0] * y[0] + dm * x[1] * y[1]) % n, (x[0] * y[1] + x[1] * y[0]) % n)


def quad_pow(d: int, n: int, base: tuple[int, int], exp: int) -> tuple[int, int]:
    acc = (1 % n, 0)
    b = base
    e = exp
    while e > 0:
        if e & 1:
            acc = quad_mul(d, n, acc, b)
        b = quad_mul(d, n, b, b)
        e >>= 1
    return acc


def quad_seed(d: int, n: int) -> tuple[int, int] | None:
    if math.gcd(25 - d, n) != 1:
        return None
    inv = pow(25 - d, -1, n)
    return (((25 + d) * inv) % n, (10 * inv) % n)


def dual_phase_band_factor(n: int) -> int:
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    for p in small_primes:
        if n % p == 0:
            return p
    s = math.isqrt(n)
    if s * s == n:
        return s
    h = math.isqrt(n - 1) + 1
    c_exp = n // 2 + 1 - h
    w0 = math.isqrt(9 * n // 8) - h + 1
    d_loc = (4 if n % 4 == 3 else 2) * (3 if n % 3 == 2 else 1)
    j0 = c_exp % d_loc
    w = (w0 - 1 - j0) // d_loc + 1 if w0 > j0 else 1

    bases: list[int] = []
    masks: list[int] = []
    prod = 1
    if n % 4 == 1:
        m = 8 if n % 8 == 5 else 16
        mask = 0
        for i in range(m):
            v = h + j0 + d_loc * i
            r = (v * v - n) % (4 * m)
            if (m == 8 and r == 4) or (m == 16 and r in (0, 16)):
                mask |= 1 << i
        bases.append(m)
        masks.append(mask)
        prod *= m
    if n % 3 == 1:
        mask = 0
        for i in range(9):
            t = (h + j0 + d_loc * i) % 9
            if (t * t) % 9 == n % 9:
                mask |= 1 << i
        bases.append(9)
        masks.append(mask)
        prod *= 9
    for p in small_primes:
        if d_loc % p == 0 or p == 3:
            continue
        if prod >= w:
            break
        sq = {(v * v) % p for v in range(p // 2 + 1)}
        nh = n % p
        mask = 0
        for i in range(p):
            v = (h + j0 + d_loc * i) % p
            if (v * v - nh) % p in sq:
                mask |= 1 << i
        bases.append(p)
        masks.append(mask)
        prod *= p

    k_bases = len(bases)
    total_cards = math.prod(m.bit_count() for m in masks)
    bands = (w + prod - 1) // prod + 1
    best_cost = None
    split_mask = 0
    for subset in range(1 << k_bases):
        sz_a = math.prod(masks[i].bit_count() for i in range(k_bases) if (subset >> i) & 1)
        sz_b = total_cards // sz_a
        cost = 14 * sz_a + 7 * sz_b + 7 * bands * sz_b
        if best_cost is None or cost < best_cost:
            best_cost = cost
            split_mask = subset

    bases_a = [bases[i] for i in range(k_bases) if (split_mask >> i) & 1]
    masks_a = [masks[i] for i in range(k_bases) if (split_mask >> i) & 1]
    bases_b = [bases[i] for i in range(k_bases) if not ((split_mask >> i) & 1)]
    masks_b = [masks[i] for i in range(k_bases) if not ((split_mask >> i) & 1)]
    mod_a = math.prod(bases_a)
    mod_b = math.prod(bases_b)

    def enum_side(bs: list[int], ms: list[int], stride: int) -> list[int]:
        cur = [0]
        cur_mod = 1
        for p, mask in zip(bs, ms):
            s_inv = pow(stride % p, -1, p)
            cm_inv = pow(cur_mod % p, -1, p)
            nxt = []
            for x in cur:
                for r in range(p):
                    if not ((mask >> r) & 1):
                        continue
                    target = (r * s_inv) % p
                    q = ((target - x) * cm_inv) % p
                    nxt.append(x + cur_mod * q)
            cur = nxt
            cur_mod *= p
        return cur

    offs_a = enum_side(bases_a, masks_a, mod_b)
    offs_b = enum_side(bases_b, masks_b, mod_a)
    inv2 = (n + 1) // 2
    step_a = pow(2, d_loc * mod_b, n)
    step_b = pow(inv2, d_loc * mod_a, n)
    table_a: dict[int, list[int]] = {}
    for t in offs_a:
        table_a.setdefault(pow(step_a, t, n), []).append(t * mod_b)
    base_b = pow(2, c_exp - j0 + d_loc * prod, n)
    keys_b = [[(base_b * pow(step_b, y, n)) % n, y * mod_a] for y in offs_b]
    band_step = pow(inv2, d_loc * prod, n)
    for k in range(bands):
        for rec in keys_b:
            key, y_step = rec
            if key in table_a:
                for x_step in table_a[key]:
                    z = x_step + y_step + k * prod
                    if z < prod or z - prod >= w:
                        continue
                    j = j0 + d_loc * (z - prod)
                    t = h + j
                    rem = t * t - n
                    y0 = math.isqrt(rem)
                    if y0 * y0 == rem and t > y0 + 1:
                        return t - y0
            if k + 1 < bands:
                rec[0] = (key * band_step) % n
    return 1


def run_dual_phase_controls() -> dict:
    clock_1891 = [pow(b, 902, 1891) for b in (2, 3, 5)]
    z1891 = quad_seed(-1, 1891)
    assert z1891 is not None
    z945 = quad_pow(-1, 1891, z1891, 945)
    trace2 = (2 * z945[0]) % 1891

    z3569 = quad_seed(3, 3569)
    assert z3569 is not None
    target3569 = quad_pow(3, 3569, z3569, 1784)
    peaks3569 = []
    unique_hit = 0
    cur = (1, 0)
    for e in range(1804):
        if cur[0] == target3569[0]:
            peaks3569.append(e)
        if cur == target3569:
            unique_hit = e
        cur = quad_mul(3, 3569, cur, z3569)

    primes = [x for x in range(29, 132) if is_prime(x)]
    total = 0
    four_cnt = 0
    two_cnt = 0
    crit_ok = True
    for i, p in enumerate(primes):
        for q in primes[i + 1 :]:
            n = p * q
            chosen = None
            for d in (-1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -10, 11, -11, 13, -13):
                if jacobi(d, p) == -1 and jacobi(d, q) == 1:
                    z = quad_seed(d, n)
                    if z is not None:
                        chosen = (d, z)
                        break
            if chosen is None:
                continue
            d, z = chosen

            def ord_in(modp: int, bound: int) -> int:
                zp = (z[0] % modp, z[1] % modp)
                best = bound
                k = 1
                while k * k <= bound:
                    if bound % k == 0:
                        if quad_pow(d, modp, zp, k) == (1, 0) and k < best:
                            best = k
                        qk = bound // k
                        if quad_pow(d, modp, zp, qk) == (1, 0) and qk < best:
                            best = qk
                    k += 1
                return best

            a = ord_in(p, p + 1)
            b = ord_in(q, q - 1)
            g = math.gcd(a, b)
            lcm = a // g * b
            v = (q - p) // 2
            if (2 * v) % a == 0 or (2 * v) % b == 0:
                continue
            target = quad_pow(d, n, z, (n - 1) // 2)
            cnt = 0
            pt = (1, 0)
            for _ in range(lcm):
                if pt[0] == target[0]:
                    cnt += 1
                pt = quad_mul(d, n, pt, z)
            total += 1
            exp_cnt = 4 if (2 * v) % g == 0 else 2
            if exp_cnt == 4:
                four_cnt += 1
            else:
                two_cnt += 1
            if cnt != exp_cnt:
                crit_ok = False

    haar_ok = True
    for n in (1891, 3569):
        for m in (2, 4, 8, 16, 32, 64):
            weights = [sum(1 for x in range(m) if (x * x - n) % m == r) for r in range(m)]
            sw = sum(weights)
            lhs = sum((m * w - sw) ** 2 for w in weights) + m * sw * sw
            rhs = m * m * sum(w * w for w in weights)
            if lhs != rhs:
                haar_ok = False

    band_targets = [
        (31, 61),
        (43, 83),
        (409, 449),
        (10_007, 11_411),
        (65_537, 73_939),
    ]
    band_factors = []
    for p, q in band_targets:
        n = p * q
        f = dual_phase_band_factor(n)
        assert f in (p, q), f"band factorizer failed on {n}"
        band_factors.append([n, min(f, n // f)])

    return {
        "clock_1891_powers": clock_1891,
        "quad_1891_z945": [z945[0], z945[1]],
        "trace2_1891": trace2,
        "peaks_3569": peaks3569,
        "unique_full_hit_3569": unique_hit,
        "sweep_semiprimes": total,
        "sweep_four_peak_count": four_cnt,
        "sweep_two_peak_count": two_cnt,
        "sweep_criterion_exact": crit_ok,
        "haar_pythagoras_exact": haar_ok,
        "band_factors": band_factors,
    }


def mont_add(
    p: tuple[Fraction, Fraction] | None,
    t: tuple[Fraction, Fraction] | None,
    a: int,
    b: int,
) -> tuple[Fraction, Fraction] | None:
    if p is None:
        return t
    if t is None:
        return p
    x, y = p
    z, w = t
    if x == z and y == -w:
        return None
    s = (y - w) / (x - z) if x != z else (3 * x * x + 2 * a * x + 1) / (2 * b * y)
    u = b * s * s - a - x - z
    v = s * (x - u) - y
    assert b * v * v == u**3 + a * u * u + u
    return (u, v)


def strip_bad(val: int, bad: int) -> int:
    x = abs(val)
    while (g := math.gcd(x, bad)) > 1:
        x //= g
    return x


def valuation(x: int, p: int) -> int:
    x = abs(x)
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def run_montgomery_and_schedule() -> dict:
    curves = 0
    pairs = 0
    content_ok = True
    rescale_ok = True
    v11_52 = 0
    v11_61 = 0
    same_pt = False
    for a in (0, 1, 3, 4, 5, 7, 8, 9):
        for t in (2, 3, 5):
            curves += 1
            b = t**3 + a * t * t + t
            bad = abs(2 * b * (a * a - 4))
            pt = (Fraction(t), Fraction(1))
            pts: list[tuple[Fraction, Fraction] | None] = [None]
            for _ in range(32):
                pts.append(mont_add(pts[-1], pt, a, b))
            for i in range(2, 17):
                for j in range(1, i):
                    pairs += 1
                    pi, pj, pd, ps = pts[i], pts[j], pts[i - j], pts[i + j]
                    assert pi is not None and pj is not None and pd is not None and ps is not None
                    x, z = pi[0].numerator, pi[0].denominator
                    y, w = pj[0].numerator, pj[0].denominator
                    d, e = pd[0].numerator, pd[0].denominator
                    u, v = ps[0].numerator, ps[0].denominator
                    cap_x = e * (x * y - z * w) ** 2
                    cap_z = d * (x * w - z * y) ** 2
                    if cap_x * v != cap_z * u:
                        content_ok = False
                    g = math.gcd(cap_x, cap_z)
                    if strip_bad(g, bad) != strip_bad(d * e, bad):
                        content_ok = False
                    f, gs, hs = 2 + i, 3 + j, i + j + 1
                    scale = (f * gs) ** 2 * hs
                    if math.gcd(scale * cap_x, scale * cap_z) != scale * g:
                        rescale_ok = False
                    if a == 0 and t == 2 and i == 5 and j == 2:
                        v11_52 = valuation(g, 11)
                    if a == 0 and t == 2 and i == 6 and j == 1:
                        v11_61 = valuation(g, 11)
                        p5, p2, p3 = pts[5], pts[2], pts[3]
                        assert p5 is not None and p2 is not None and p3 is not None
                        x5, z5 = p5[0].numerator, p5[0].denominator
                        x2, z2 = p2[0].numerator, p2[0].denominator
                        d3, e3 = p3[0].numerator, p3[0].denominator
                        r1x = e3 * (x5 * x2 - z5 * z2) ** 2
                        r1z = d3 * (x5 * z2 - z5 * x2) ** 2
                        same_pt = (r1x * cap_z == r1z * cap_x)

    horizon_ok = True
    base = list(range(24))
    pre, win, tail = base[:6], base[6:18], base[18:]
    perm = [x for x in win if x % 3 == 0] + [x for x in win if x % 3 != 0]
    s1 = pre + win + tail
    s2 = pre + perm + tail
    for target in range(24):
        in1 = target in s1[:18]
        in2 = target in s2[:18]
        if in1 != in2 or (not in1 and s1.index(target) != s2.index(target)):
            horizon_ok = False

    fiber_ok = True
    for m in (5, 7, 11, 13):
        for k in (2, 3, 6):
            d = 2 * k
            for n in range(50):
                for t in range(1, 5):
                    n2 = n + m * d * t
                    if (k * n2) % m != (k * n) % m or (n2 // k) % m != (n // k) % m or n2 % k != n % k:
                        fiber_ok = False

    return {
        "curves_tested": curves,
        "pairs_tested": pairs,
        "all_content_exact": content_ok,
        "all_rescale_exact": rescale_ok,
        "witness_v11_5p_plus_2p": v11_52,
        "witness_v11_6p_plus_p": v11_61,
        "witness_same_projective_point": same_pt,
        "horizon_invariance_exact": horizon_ok,
        "quotient_fiber_exact": fiber_ok,
    }


def compute_summary() -> dict:
    return {
        "monotone_rebound": run_monotone_rebound(),
        "shift_counter": run_shift_counter(),
        "newton_cycles": run_newton_and_cycles(),
        "corridor": run_corridor_controls(),
        "lost_bit": run_lost_bit_controls(),
        "dual_phase": run_dual_phase_controls(),
        "montgomery_schedule": run_montgomery_and_schedule(),
    }


def flatten_summary(summary: dict) -> list[tuple[str, str]]:
    rows: list[tuple[str, str]] = []
    for section, payload in summary.items():
        for key, value in payload.items():
            rows.append((f"{section}.{key}", json.dumps(value, separators=(",", ":"))))
    return rows


def check_controls_csv(path: Path, summary: dict) -> None:
    expected = dict(flatten_summary(summary))
    with path.open() as inp:
        actual = {row["metric"]: row["value"] for row in csv.DictReader(inp)}
    if actual != expected:
        diff = {k: (actual.get(k), expected.get(k)) for k in set(actual) | set(expected) if actual.get(k) != expected.get(k)}
        raise AssertionError(f"controls.csv mismatch: {diff}")


def main(argv: list[str]) -> int:
    summary = compute_summary()
    if "--write-csv" in argv:
        with CONTROLS_CSV.open("w", newline="") as out:
            w = csv.writer(out, lineterminator="\n")
            w.writerow(["metric", "value"])
            w.writerows(flatten_summary(summary))
        print(f"Wrote {CONTROLS_CSV}")
        return 0
    check_controls_csv(CONTROLS_CSV, summary)
    rust_bin = next((a for a in argv[1:] if not a.startswith("-")), None)
    if rust_bin:
        raw = subprocess.check_output([rust_bin, "--json"], text=True)
        rust_summary = json.loads(raw)
        if rust_summary != summary:
            raise AssertionError("Rust and Python reference summaries disagree")
        print("Rust/Python bit-for-bit parity verified across all 7 control families.")
    else:
        print("Python reference verified against controls.csv across all 7 control families.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
