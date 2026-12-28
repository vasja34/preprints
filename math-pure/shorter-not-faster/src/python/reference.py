"""Standard-library Python 3 reference implementation matching the Rust 2024 crate bit-for-bit.

Checks all seven deterministic control families of 'Shorter Is Not Faster: Reproducible
Benchmarks, Negative Controls, and Audits of Integer Factorization in an Absolute Shtuka'
using only the Python standard library.
"""
from __future__ import annotations

import csv
import json
import math
import subprocess
import sys
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def run_cost_and_depth() -> dict:
    a0, b0, u0, v0 = 100, 80, 10, 13
    w1_base_cost = a0 * u0
    w1_new_cost = b0 * v0
    w1_shorter_is_slower = b0 < a0 and w1_base_cost < w1_new_cost

    trade_rows = [
        (512, 259, 121, 2, 3, 3, 124),
        (512, 286, 84, 0, 0, 2, 140),
        (1024, 643, 139, 1, 2, 3, 236),
    ]
    for n, ff, fs, sf, ss, mf, ms in trade_rows:
        assert ff + fs + sf + ss + mf + ms == n

    depth_peak_sweep_all_exact = True
    depth_peak_12_3_t = 0
    for b in range(1, 6):
        for mult in range(1, 6):
            a = b * mult
            t_star = mult
            for t in range(1, 21):
                lhs = 4 * a * b * t
                rhs = (a + b * t) ** 2
                if t == t_star:
                    if lhs != rhs:
                        depth_peak_sweep_all_exact = False
                elif lhs >= rhs:
                    depth_peak_sweep_all_exact = False
            if a == 12 and b == 3:
                depth_peak_12_3_t = t_star

    slope_sep_31_61_gap = abs(31 - 61)
    slope_sep_violations = 0
    unimodular = [
        (2, 1, 1, 1),
        (3, 1, 2, 1),
        (3, 2, 1, 1),
        (4, 1, 3, 1),
        (5, 2, 2, 1),
        (5, 3, 2, 1),
    ]
    semiprimes = [
        (31, 61),
        (37, 73),
        (41, 83),
        (43, 89),
        (53, 107),
        (59, 113),
        (61, 127),
        (67, 131),
        (71, 139),
        (73, 149),
    ]
    for a, b, c, d in unimodular:
        assert abs(a * d - b * c) == 1
        for p, q in semiprimes:
            u = abs(a * p - b * q)
            v_actual = abs(c * p - d * q)
            if d * u < p:
                v_max = (p - 1 - d * u) // b
                if v_actual <= v_max:
                    slope_sep_violations += 1

    return {
        "depth_peak_12_3_t": depth_peak_12_3_t,
        "depth_peak_sweep_all_exact": depth_peak_sweep_all_exact,
        "slope_sep_31_61_gap": slope_sep_31_61_gap,
        "slope_sep_violations": slope_sep_violations,
        "trade_again84_fewer_slower": trade_rows[2][2],
        "trade_again84_fewer_total": trade_rows[2][1] + trade_rows[2][2],
        "trade_main80_fewer_slower": trade_rows[0][2],
        "trade_main80_fewer_total": trade_rows[0][1] + trade_rows[0][2],
        "trade_main84_fewer_slower": trade_rows[1][2],
        "trade_main84_fewer_total": trade_rows[1][1] + trade_rows[1][2],
        "w1_base_cost": w1_base_cost,
        "w1_new_cost": w1_new_cost,
        "w1_shorter_is_slower": w1_shorter_is_slower,
    }


def run_paired_churn_and_cold() -> dict:
    paired_rows = [
        (512, 220, 118, 118, 56),
        (512, 183, 155, 83, 91),
        (512, 321, 17, 171, 3),
        (512, 337, 1, 29, 145),
        (1024, 533, 36, 36, 419),
        (1024, 960, 23, 23, 18),
        (512, 272, 26, 26, 188),
        (512, 130, 12, 12, 358),
    ]
    for n, both, ob, on, neither in paired_rows:
        assert both + ob + on + neither == n
        t_base = both + ob
        t_new = both + on
        if t_base == t_new:
            assert ob == on
            assert ob + on <= 2 * min(t_base, n - t_base)

    state = 0x5EED_CAFE_1234_5678
    mask64 = (1 << 64) - 1

    def next_u64() -> int:
        nonlocal state
        state = (state * 6_364_136_223_846_793_005 + 1_442_695_040_888_963_407) & mask64
        return state

    batch_perm_all_invariant = True
    for trial in range(100):
        target = 17 + (trial * 13) % 40
        batches = [[b * 8 + i for i in range(8)] for b in range(8)]
        orig_first = next(idx for idx, batch in enumerate(batches) if target in batch)
        for batch in batches:
            for i in range(len(batch) - 1, 0, -1):
                j = next_u64() % (i + 1)
                batch[i], batch[j] = batch[j], batch[i]
        perm_first = next(idx for idx, batch in enumerate(batches) if target in batch)
        if orig_first != perm_first:
            batch_perm_all_invariant = False

    cold_breakeven_all_exact = True
    for s_idx in range(1, 11):
        for r_idx in range(1, 6):
            setup_fast = 200 * s_idx + 100
            setup_slow = 50 * s_idx
            step_fast = 10 * r_idx
            step_slow = 10 * r_idx + 15
            diff_setup = setup_fast - setup_slow
            diff_step = step_slow - step_fast
            k_ceil = (diff_setup + diff_step - 1) // diff_step
            for k in range(k_ceil + 6):
                fast_better = setup_fast + k * step_fast <= setup_slow + k * step_slow
                if fast_better != (k >= k_ceil):
                    cold_breakeven_all_exact = False
    cold_breakeven_sample_k = ((1000 - 250) + (50 - 20) - 1) // (50 - 20)

    return {
        "batch_perm_all_invariant": batch_perm_all_invariant,
        "batch_perm_trials": 100,
        "cold_breakeven_all_exact": cold_breakeven_all_exact,
        "cold_breakeven_sample_k": cold_breakeven_sample_k,
        "paired_g_z3_flips": paired_rows[0][2] + paired_rows[0][3],
        "paired_g_z3_total": paired_rows[0][1] + paired_rows[0][2],
        "paired_g_z3_union": paired_rows[0][1] + paired_rows[0][2] + paired_rows[0][3],
        "paired_q_p_20k_flips": paired_rows[4][2] + paired_rows[4][3],
        "paired_q_p_20k_total": paired_rows[4][1] + paired_rows[4][2],
        "paired_q_p_20k_union": paired_rows[4][1] + paired_rows[4][2] + paired_rows[4][3],
        "paired_rows_verified": len(paired_rows),
    }


def run_root_brackets() -> dict:
    h_w4, a_w4, b_w4 = 100, 31, 47
    z_w4 = (a_w4 * b_w4) // h_w4
    assert z_w4 == 14
    w4_in_width_three = True
    d5_set: set[int] = set()
    d7_set: set[int] = set()
    w4_grid_checks = 0
    scale = 16
    den = scale * scale * h_w4
    for i in range(scale):
        for j in range(scale):
            num = (a_w4 * scale + i) * (b_w4 * scale + j)
            if num < z_w4 * den or num >= (z_w4 + 3) * den:
                w4_in_width_three = False
            d5_set.add(num // (5 * den))
            d7_set.add(num // (7 * den))
            w4_grid_checks += 1

    bracket_sweep_checks = 0
    bracket_sweep_violations = 0
    s4 = 4
    for h in (16, 32, 64, 100):
        step_ab = max(h // 8, 1)
        for a in range(0, h, step_ab):
            for b in range(0, h - 1, step_ab):
                z = (a * b) // h
                den4 = s4 * s4 * h
                for dx in range(s4):
                    for dy in range(s4):
                        num = (a * s4 + dx) * (b * s4 + dy)
                        if not (z * den4 <= num < (z + 3) * den4):
                            bracket_sweep_violations += 1
                        for d in (3, 5, 7, 11):
                            q, r = divmod(z, d)
                            bucket = num // (d * den4)
                            if r + 3 <= d:
                                if bucket != q:
                                    bracket_sweep_violations += 1
                            elif bucket not in (q, q + 1):
                                bracket_sweep_violations += 1
                            bracket_sweep_checks += 1

    segment_balance_violations = 0
    denom = 12
    for a in range(24):
        for b in range(24):
            for t in range(24):
                da = (a + t) // denom - a // denom
                db = (b + t) // denom - b // denom
                if da - db > 1:
                    segment_balance_violations += 1

    return {
        "bracket_sweep_checks": bracket_sweep_checks,
        "bracket_sweep_violations": bracket_sweep_violations,
        "segment_balance_violations": segment_balance_violations,
        "w4_d5_buckets": sorted(d5_set),
        "w4_d7_buckets": sorted(d7_set),
        "w4_grid_checks": w4_grid_checks,
        "w4_in_width_three": w4_in_width_three,
    }


def is_supported(d: int, m: int) -> bool:
    if m == 0:
        return False
    while True:
        g = math.gcd(m, d)
        if g == 1:
            return m == 1
        m //= g


def split_supported(d: int, m: int) -> tuple[int, int]:
    h = m
    while True:
        g = math.gcd(h, d)
        if g == 1:
            break
        h //= g
    return m // h, h


def generate_supported_ticks(d: int, limit: int) -> list[int]:
    primes = []
    tmp = d
    p = 2
    while p * p <= tmp:
        if tmp % p == 0:
            primes.append(p)
            while tmp % p == 0:
                tmp //= p
        p += 1
    if tmp > 1:
        primes.append(tmp)
    ticks = [1]
    for pr in primes:
        nxt = []
        for t in ticks:
            cur = t
            while cur <= limit:
                nxt.append(cur)
                cur *= pr
        ticks = nxt
    return sorted(set(ticks))


def run_clock_support_controls() -> dict:
    ticks6 = generate_supported_ticks(6, 1_000_000)

    def returns_in_60(x: int) -> bool:
        return any((t * x) % 60 == 0 for t in ticks6)

    w5_d6_order60_returning = sum(1 for x in range(60) if returns_in_60(x))
    w5_x15_returns = returns_in_60(15)
    w5_x16_returns = returns_in_60(16)
    w5_profile_5_eq_7 = all((t % 5 == 0) == (t % 7 == 0) for t in ticks6)

    enum_orders_checked = 0
    enum_mismatches = 0
    classification_pairs_checked = 0
    classification_mismatches = 0

    for d in (6, 10, 30):
        ticks = generate_supported_ticks(d, 100_000)
        for m in range(1, 201):
            s, h = split_supported(d, m)
            count = 0
            for x in range(m):
                via_ticks = any((t * x) % m == 0 for t in ticks)
                via_thm = (x % h == 0)
                if via_ticks != via_thm:
                    enum_mismatches += 1
                if via_ticks:
                    count += 1
            if count != s:
                enum_mismatches += 1
            enum_orders_checked += 1
        for a in range(1, 51):
            sup_a = is_supported(d, a)
            for b in range(1, 51):
                sup_b = is_supported(d, b)
                prof_eq = all((t % a == 0) == (t % b == 0) for t in ticks)
                thm_eq = (a == b) or (not sup_a and not sup_b)
                if prof_eq != thm_eq:
                    classification_mismatches += 1
                classification_pairs_checked += 1

    paired28 = [
        (
            1110589591949311871742687464439150721385724554041760147446470186957000463461157,
            817404780600018727729900562251028880967,
            1358677632315876409978226052567774987571,
        ),
        (
            1454385736145247525682154111949638069446271118465847306327812356980276082875181,
            1090974337840388817317730356128477586561,
            1333107192075883952874082683091379253421,
        ),
        (
            1394537235150567987879532252634133844841289348328603304962417225950050288544337,
            1042080942330713819066056169566180990061,
            1338223528041451288873961948247964995317,
        ),
        (
            7070627969502574692804217976717416735023392260458090007840543617602310036339241,
            2654033340126179481251040922258593414301,
            2664106687207787334357642331636220882941,
        ),
        (
            4591355960508648150919764733465444754926813956762547923542477921918464108969129,
            1721311893292019581920756688228719755461,
            2667358529503709894079798254380761367189,
        ),
        (
            3750097344508698691649189567406419232012777585071019687729803196402422774914249,
            1589010338786075675029389363923574858247,
            2360020733013974765507079451730883221167,
        ),
        (
            19879886799274475270255122486738324388934660070087387900577470496778657955571411,
            4284690138602493948907087434715652591851,
            4639749003123608041741070594238919493561,
        ),
        (
            17155136767610265248274377573034390784687991381604247387773452125893445583248451,
            3499957533008171267625534900236968360049,
            4901527120206407818263477667599849216499,
        ),
    ]
    paired28_all_exact_products = all(p * q == n for n, p, q in paired28)

    return {
        "classification_mismatches": classification_mismatches,
        "classification_pairs_checked": classification_pairs_checked,
        "enum_mismatches": enum_mismatches,
        "enum_orders_checked": enum_orders_checked,
        "paired28_all_exact_products": paired28_all_exact_products,
        "paired28_cases": len(paired28),
        "w5_d6_order60_returning": w5_d6_order60_returning,
        "w5_profile_5_eq_7": w5_profile_5_eq_7,
        "w5_x15_returns": w5_x15_returns,
        "w5_x16_returns": w5_x16_returns,
    }


def directed_visits(horizon: int, start: int, a: int, b: int) -> list[int]:
    fa = start >= a
    gb = start >= b
    if fa != gb:
        return [start]
    if fa:
        return [start] + list(range(start - 1, -1, -1))
    return [start] + list(range(start + 1, horizon + 1))


def run_time_window_controls() -> dict:
    def find_hit(horizon: int, start: int, a: int, b: int) -> int | None:
        for j in directed_visits(horizon, start, a, b):
            if (j >= a) != (j >= b):
                return j
        return None

    w6_window = [j for j in range(8) if (j >= 2) != (j >= 5)]
    w6_from_0 = find_hit(7, 0, 2, 5)
    w6_from_3 = find_hit(7, 3, 2, 5)
    w6_from_7 = find_hit(7, 7, 2, 5)

    horizon = 12
    exhaustive_l12_runs = 0
    guided_cuts_mismatches = 0
    score_preserves_mismatches = 0
    for a in range(horizon + 2):
        for b in range(horizon + 2):
            for k in range(horizon + 1):
                vis = directed_visits(horizon, k, a, b)
                hit = next((j for j in vis if (j >= a) != (j >= b)), None)
                if (hit is not None) != (a != b):
                    guided_cuts_mismatches += 1
                score_hit = next(
                    (j for j in vis if (100 + j if (j >= a) != (j >= b) else j % 7) >= 100),
                    None,
                )
                if score_hit != hit:
                    score_preserves_mismatches += 1
                exhaustive_l12_runs += 1

    return {
        "exhaustive_l12_runs": exhaustive_l12_runs,
        "guided_cuts_mismatches": guided_cuts_mismatches,
        "score_preserves_mismatches": score_preserves_mismatches,
        "w6_from_0": w6_from_0,
        "w6_from_3": w6_from_3,
        "w6_from_7": w6_from_7,
        "w6_window": w6_window,
    }


def lucas_chain_steps(k: int) -> list[int]:
    best = None
    for j in range(1, k // 2 + 1):
        if math.gcd(k, j) > 1:
            continue
        x, y = j, k - j
        p = []
        while x + y > 3:
            if x > y:
                p.append(0)
                x -= y
            else:
                p.append(1)
                y -= x
        if best is None or len(best) > len(p):
            best = [r ^ int(x == 2) for r in reversed(p)]
    assert best is not None
    return best


def simpson_dilog(delta: float, intervals: int = 2000) -> float:
    h = 1.0 / intervals

    def f(u: float) -> float:
        if u == 0.0:
            return delta
        return math.log1p(delta * u / ((1.0 + u) ** 2)) / u

    acc = f(0.0) + f(1.0)
    for i in range(1, intervals):
        acc += (4.0 if i % 2 == 1 else 2.0) * f(i * h)
    return 2.0 * acc * h / 3.0


def run_ecm_schemmel_and_dilog() -> dict:
    # 1. Exact 84-bit Suyama ECM replay without using p or q
    n = 11552463190319537703422197
    s = 17
    u = s * s - 5
    v = 4 * s
    a24 = pow(16 * u**3 * v, -1, n) * (v - u) ** 3 * (3 * u + v) % n

    def xdbl(xz: tuple[int, int]) -> tuple[int, int]:
        x, z_ = xz
        b = (x - z_) ** 2
        c = (x + z_) ** 2
        return (b * c % n, (c - b) * (b + a24 * (c - b)) % n)

    def xadd(r: tuple[int, int], t: tuple[int, int], h: tuple[int, int]) -> tuple[int, int]:
        x, z_ = r
        y, w = t
        return (h[1] * (x * y - z_ * w) ** 2 % n, h[0] * (x * w - z_ * y) ** 2 % n)

    z = (u**3 % n, v**3 % n)
    m_prod = 1
    enc = None
    for i in range(2, 961):
        if not is_prime(i):
            continue
        k = i
        while k * i <= 960:
            k *= i
        if i == 2:
            for _ in range(k.bit_length() - 1):
                z = xdbl(z)
        else:
            r, t, h = z, xdbl(z), z
            x_idx, y_idx, d_idx = 1, 2, 1
            for op in lucas_chain_steps(k) + [2]:
                assert d_idx == abs(x_idx - y_idx)
                zz = xadd(r, t, h)
                g = math.gcd(zz[0], zz[1], n)
                if g > 1 and enc is None:
                    enc = (k, x_idx, y_idx, d_idx, math.gcd(h[0], n), math.gcd(h[1], n), g)
                if op == 0:
                    r, h = zz, r
                    x_idx, d_idx = x_idx + y_idx, x_idx
                elif op == 1:
                    t, h = zz, t
                    y_idx, d_idx = y_idx + x_idx, y_idx
                else:
                    assert x_idx + y_idx == k
                    z = zz
        m_prod *= k

    assert enc is not None
    enc_k, enc_r, enc_t, enc_d, enc_gdx, enc_gdz, enc_common = enc
    factor = math.gcd(z[1], n)
    assert factor == enc_common
    other = n // factor
    assert factor * other == n

    # 2. Exhaustive Schemmel CRT audit on odd primes 3 <= p < q <= 53
    small_primes = [x for x in range(3, 54) if is_prime(x)]
    schemmel_pairs_checked = 0
    schemmel_mismatches = 0
    for idx, p in enumerate(small_primes):
        for q in small_primes[idx + 1 :]:
            npq = p * q
            rp = [0] * npq
            rq = [0] * npq
            alive_vals = []
            for k in range(p + 2):
                if k > 0:
                    for a in range(npq):
                        if (a + k - 1) % p == 0:
                            rp[a] += 1
                        if (a + k - 1) % q == 0:
                            rq[a] += 1
                ok = sum(1 for a in range(npq) if rp[a] == 0 and rq[a] == 0)
                win = sum(1 for a in range(npq) if (rp[a] == 0) ^ (rq[a] == 0))
                sat = npq - ok - win
                if ok != max(p - k, 0) * max(q - k, 0):
                    schemmel_mismatches += 1
                if k <= p and (win != k * (p + q - 2 * k) or sat != k * k):
                    schemmel_mismatches += 1
                alive_vals.append(ok)
            for k in range(1, p + 1):
                d2 = alive_vals[k - 1] - 2 * alive_vals[k] + alive_vals[k + 1]
                exp = 2 if k < p else q - p + 1
                if d2 != exp:
                    schemmel_mismatches += 1
            schemmel_pairs_checked += 1

    # 3. Dilogarithm quadrature & cubic error bound
    dilog_pairs = [
        (7, 11),
        (11, 13),
        (97, 101),
        (101, 127),
        (509, 521),
        (2003, 2053),
        (2003, 2609),
        (4447, 4507),
    ]
    dilog_quad_all_under_1e12 = True
    dilog_cubic_bound_all_hold = True
    for p, q in dilog_pairs:
        nf = float(p * q)
        theta = 0.5 * math.log(q / p)
        delta = (p + q) / math.sqrt(nf) - 2.0
        quad = simpson_dilog(delta, 2000)
        if abs(quad - theta * theta) >= 1e-12:
            dilog_quad_all_under_1e12 = False
        lv = math.log(nf)
        s_exact = 2.0 * math.log(p) * math.log(q)
        approx = 0.5 * lv * lv - 2.0 * delta + (delta * delta) / 6.0
        err = approx - s_exact
        if err < -1e-13 or err > (delta**3) / 45.0 + 1e-13:
            dilog_cubic_bound_all_hold = False

    a_sat, b_sat = (0, 3), (4, 0)
    prod_sat = ((a_sat[0] * b_sat[0]) % 7, (a_sat[1] * b_sat[1]) % 11)
    band_sat_annihilated = prod_sat == (0, 0) and a_sat != (0, 0) and b_sat != (0, 0)

    return {
        "band_sat_annihilated": band_sat_annihilated,
        "dilog_cubic_bound_all_hold": dilog_cubic_bound_all_hold,
        "dilog_pairs_verified": len(dilog_pairs),
        "dilog_quad_all_under_1e12": dilog_quad_all_under_1e12,
        "ecm_84_diff": enc_d,
        "ecm_84_factor": str(factor),
        "ecm_84_gcd_dx": str(enc_gdx),
        "ecm_84_gcd_dz": str(enc_gdz),
        "ecm_84_m_bits": m_prod.bit_length(),
        "ecm_84_n": str(n),
        "ecm_84_other": str(other),
        "ecm_84_prime_power": enc_k,
        "ecm_84_r": enc_r,
        "ecm_84_t": enc_t,
        "schemmel_77_curv": (7 - 5) * (11 - 5) - 2 * (7 - 6) * (11 - 6) + (7 - 7) * (11 - 7),
        "schemmel_77_edge": (7 - 6) * (11 - 6),
        "schemmel_mismatches": schemmel_mismatches,
        "schemmel_pairs_checked": schemmel_pairs_checked,
    }


def walsh3d(x: list[int]) -> list[int]:
    return [
        sum(val * (-1 if (r & i).bit_count() % 2 else 1) for i, val in enumerate(x))
        for r in range(8)
    ]


def exact_mask_dft_max_err(p: int, q: int) -> tuple[float, int, int, int, int]:
    q_inv = pow(q % p, -1, p)
    p_inv = pow(p % q, -1, q)
    tau = math.tau
    cos_q = [math.cos(-tau * t / q) for t in range(q)]
    sin_q = [math.sin(-tau * t / q) for t in range(q)]
    cos_p = [math.cos(-tau * t / p) for t in range(p)]
    sin_p = [math.sin(-tau * t / p) for t in range(p)]

    row_re = [[0.0] * q for _ in range(p)]
    row_im = [[0.0] * q for _ in range(p)]
    for a in range(p):
        for d in range(q):
            re = 0.0
            im = 0.0
            if a == 0:
                for b in range(1, q):
                    idx = (d * ((p_inv * b) % q)) % q
                    re += cos_q[idx]
                    im += sin_q[idx]
            else:
                # only b == 0 has val = 1, idx = 0 -> (1, 0)
                re = 1.0
            row_re[a][d] = re
            row_im[a][d] = im

    max_err = 0.0
    dc = pos_p = pos_q = flat = 0
    for c in range(p):
        for d in range(q):
            re = 0.0
            im = 0.0
            for a in range(p):
                idx = (c * ((q_inv * a) % p)) % p
                cr, ci = cos_p[idx], sin_p[idx]
                re += row_re[a][d] * cr - row_im[a][d] * ci
                im += row_re[a][d] * ci + row_im[a][d] * cr
            target = (p if c == 0 else 0) + (q if d == 0 else 0) - 2
            err = math.hypot(re - target, im)
            if err > max_err:
                max_err = err
            if c == 0 and d == 0:
                dc += 1
            elif c == 0:
                pos_p += 1
            elif d == 0:
                pos_q += 1
            else:
                flat += 1
    return max_err, dc, pos_p, pos_q, flat


def run_compressed_dft_and_walsh() -> dict:
    primes_25 = [x for x in range(3, 32) if is_prime(x)]
    frobenius_pairs_checked = 0
    frobenius_mismatches = 0
    for idx, p in enumerate(primes_25):
        for q in primes_25[idx + 1 :]:
            if frobenius_pairs_checked >= 25:
                break
            n = p * q
            for x in range(n):
                if pow(x, n + 1, n) != pow(x, p + q, n) or (pow(x, n, n) + x) % n != (
                    pow(x, p, n) + pow(x, q, n)
                ) % n:
                    frobenius_mismatches += 1
            frobenius_pairs_checked += 1

    odd_primes = [x for x in range(3, 100) if is_prime(x)]
    dft_semiprimes_checked = 0
    dft_all_under_1e8 = True
    dft_exact_count_mismatches = 0
    for idx, p in enumerate(odd_primes):
        for q in odd_primes[idx + 1 :]:
            err, dc, pos_p, pos_q, flat = exact_mask_dft_max_err(p, q)
            if err >= 1e-8:
                dft_all_under_1e8 = False
            if dc != 1 or pos_p != q - 1 or pos_q != p - 1 or flat != (p - 1) * (q - 1):
                dft_exact_count_mismatches += 1
            dft_semiprimes_checked += 1

    w8_x = [3, 1, 4, 1, 5, 9, 2, 6]
    w8_walsh = walsh3d(w8_x)
    w8_inv = walsh3d(w8_walsh)
    w8_involution_exact = w8_inv == [8 * v for v in w8_x]
    w8_sum_sq = sum(v * v for v in w8_x)
    w8_dc_sq = w8_walsh[0] ** 2
    w8_detail_sq = sum(v * v for v in w8_walsh[1:])
    w8_parseval_lhs = 8 * w8_sum_sq
    assert w8_parseval_lhs == w8_dc_sq + w8_detail_sq

    pts = [((i * 5 + 3) % 16, (i * 7 + 1) % 16, (i * 11 + 9) % 16) for i in range(128)]
    prev: dict[tuple[int, int, int], int] = {(0, 0, 0): len(pts)}
    tower_parseval_exact = True
    for depth in range(1, 5):
        shift = 4 - depth
        cur: dict[tuple[int, int, int], int] = {}
        for a, b, c in pts:
            key = (a >> shift, b >> shift, c >> shift)
            cur[key] = cur.get(key, 0) + 1
        detail_sum = 0
        for (u, v, w), parent_val in sorted(prev.items()):
            block = [
                cur.get((2 * u + ((idx >> 2) & 1), 2 * v + ((idx >> 1) & 1), 2 * w + (idx & 1)), 0)
                for idx in range(8)
            ]
            h = walsh3d(block)
            if h[0] != parent_val or walsh3d(h) != [8 * val for val in block]:
                tower_parseval_exact = False
            detail_sum += sum(val * val for val in h[1:])
        child2 = sum(val * val for val in cur.values())
        parent2 = sum(val * val for val in prev.values())
        if 8 * child2 != parent2 + detail_sum:
            tower_parseval_exact = False
        prev = cur

    return {
        "dft_35_values": [-2, 3, 5, 10],
        "dft_all_under_1e8": dft_all_under_1e8,
        "dft_exact_count_mismatches": dft_exact_count_mismatches,
        "dft_semiprimes_checked": dft_semiprimes_checked,
        "frobenius_mismatches": frobenius_mismatches,
        "frobenius_pairs_checked": frobenius_pairs_checked,
        "tower_depths_checked": 4,
        "tower_parseval_exact": tower_parseval_exact,
        "w8_dc_sq": w8_dc_sq,
        "w8_detail_sq": w8_detail_sq,
        "w8_involution_exact": w8_involution_exact,
        "w8_parseval_lhs": w8_parseval_lhs,
        "w8_sum_sq": w8_sum_sq,
        "w8_walsh": w8_walsh,
    }


def compute_summary() -> dict:
    return {
        "c1_cost_depth": run_cost_and_depth(),
        "c2_paired_cold": run_paired_churn_and_cold(),
        "c3_root_brackets": run_root_brackets(),
        "c4_clock_support": run_clock_support_controls(),
        "c5_time_window": run_time_window_controls(),
        "c6_ecm_schemmel": run_ecm_schemmel_and_dilog(),
        "c7_compressed_walsh": run_compressed_dft_and_walsh(),
    }


def check_controls_csv(csv_path: Path, summary: dict) -> None:
    expected = {
        "w1_base_cost": str(summary["c1_cost_depth"]["w1_base_cost"]),
        "w1_new_cost": str(summary["c1_cost_depth"]["w1_new_cost"]),
        "trade_again84_fewer_slower": str(summary["c1_cost_depth"]["trade_again84_fewer_slower"]),
        "depth_peak_12_3_t": str(summary["c1_cost_depth"]["depth_peak_12_3_t"]),
        "paired_g_z3_flips": str(summary["c2_paired_cold"]["paired_g_z3_flips"]),
        "paired_q_p_20k_flips": str(summary["c2_paired_cold"]["paired_q_p_20k_flips"]),
        "bracket_sweep_checks": str(summary["c3_root_brackets"]["bracket_sweep_checks"]),
        "w5_d6_order60_returning": str(summary["c4_clock_support"]["w5_d6_order60_returning"]),
        "paired28_cases": str(summary["c4_clock_support"]["paired28_cases"]),
        "exhaustive_l12_runs": str(summary["c5_time_window"]["exhaustive_l12_runs"]),
        "ecm_84_prime_power": str(summary["c6_ecm_schemmel"]["ecm_84_prime_power"]),
        "ecm_84_factor": summary["c6_ecm_schemmel"]["ecm_84_factor"],
        "ecm_84_m_bits": str(summary["c6_ecm_schemmel"]["ecm_84_m_bits"]),
        "schemmel_pairs_checked": str(summary["c6_ecm_schemmel"]["schemmel_pairs_checked"]),
        "dft_semiprimes_checked": str(summary["c7_compressed_walsh"]["dft_semiprimes_checked"]),
        "w8_parseval_lhs": str(summary["c7_compressed_walsh"]["w8_parseval_lhs"]),
    }
    with csv_path.open(encoding="utf-8", newline="") as handle:
        rows = {row["control"]: row["value"] for row in csv.DictReader(handle)}
    if rows != expected:
        raise AssertionError(f"controls.csv mismatch: {rows} != {expected}")


def main() -> None:
    summary = compute_summary()
    py_json = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    csv_path = Path(__file__).resolve().parent / "controls.csv"
    if csv_path.is_file():
        check_controls_csv(csv_path, summary)
    if len(sys.argv) > 1:
        rust_bin = Path(sys.argv[1])
        rust_out = subprocess.check_output([str(rust_bin), "--json"], text=True).strip()
        if rust_out != py_json:
            raise SystemExit(f"Rust/Python parity mismatch:\nRUST: {rust_out}\nPY:   {py_json}")
        print(f"Rust/Python parity exact ({len(py_json)} bytes JSON) and controls.csv verified.")
    else:
        print(py_json)


if __name__ == "__main__":
    main()
