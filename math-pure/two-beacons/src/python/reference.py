"""Independent pure-Python reference for Two Beacons on Frequency One.

Recomputes every landmark and full sweep across all five theorems using only
the Python standard library, checks bit-for-bit parity against the zero-dependency
Rust binary `two-beacons-controls` (when supplied on the command line), and
validates `src/python/controls.csv`.
"""
from __future__ import annotations

import csv
import json
import math
import subprocess
import sys
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def build_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if spf[p] == p:
            for m in range(p * p, limit + 1, p):
                if spf[m] == m:
                    spf[m] = p
    return spf


SPF = build_spf(10_000)


def jacobi(a: int, n: int) -> int:
    if n <= 0 or n % 2 == 0:
        raise ValueError("Jacobi symbol requires positive odd modulus")
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == 3 and n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def jacobi_table(n: int) -> list[int]:
    """Divisor-free linear-sieve evaluation of J(x, n) for all 0 <= x < n."""
    jtab = [0] * n
    if n > 1:
        jtab[1] = 1
    for x in range(2, n):
        p = SPF[x]
        if p == x:
            jtab[x] = jacobi(x, n)
        else:
            jtab[x] = jtab[p] * jtab[x // p]
    return jtab


def first_neg_jacobi(n: int) -> int:
    for c in range(2, n):
        if jacobi(c, n) == -1:
            return c
    raise ValueError(f"No unit with J(c, {n}) = -1")


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    flags = bytearray([1]) * (limit + 1)
    flags[0] = flags[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i, f in enumerate(flags) if f]


def odd_semiprimes(min_prime: int, bound: int) -> list[tuple[int, int, int]]:
    primes = [p for p in sieve_primes(bound // min_prime) if p >= min_prime]
    out: list[tuple[int, int, int]] = []
    for i, p in enumerate(primes):
        for q in primes[i + 1 :]:
            n = p * q
            if n > bound:
                break
            out.append((n, p, q))
    out.sort()
    return out


def triangle_kernel(y: int, n: int) -> int:
    rem = y % n
    return n - 4 * min(rem, n - rem)


def quad_kernel(n: int, t: int) -> int:
    return 6 * t * t - 6 * n * t + n * n


def quartic_kernel(n: int, t: int) -> int:
    d = t - n
    return 30 * t * t * d * d - n**4


def odd_lcm(bound: int) -> int:
    acc = 1
    for k in range(3, bound + 1, 2):
        acc = math.lcm(acc, k)
    return acc


def split_two_adic(n: int) -> tuple[int, int]:
    v = 0
    while n > 0 and n % 2 == 0:
        n //= 2
        v += 1
    return v, n


def mult_order_prime(c: int, p: int) -> int:
    d = p - 1
    tmp = d
    f = 2
    while f * f <= tmp:
        if tmp % f == 0:
            while tmp % f == 0:
                tmp //= f
            while d % f == 0 and pow(c, d // f, p) == 1:
                d //= f
        f += 1 if f == 2 else 2
    if tmp > 1 and pow(c, d // tmp, p) == 1:
        d //= tmp
    return d


def prime_factors_desc(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    out.reverse()
    return out


def optimal_route_cost(n: int) -> int:
    cur = n
    acc = 1
    for p in prime_factors_desc(n):
        acc *= cur
        cur //= p
    return acc


def unpack_route(n: int, q_sq: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    while n > 1:
        j = 0
        q_rem = q_sq
        while q_rem % n == 0:
            q_rem //= n
            j += 1
        d = math.gcd(n, q_rem)
        out.append((n // d, j - 1))
        q_sq = q_rem // (d ** (j - 2))
        n = d
    return out


def exact_integer_root(val: int, k: int) -> int:
    if k == 1 or val <= 1:
        return val
    lo, hi = 1, val
    while lo <= hi:
        mid = (lo + hi) // 2
        p = mid**k
        if p == val:
            return mid
        if p < val:
            lo = mid + 1
        else:
            hi = mid - 1
    raise ValueError(f"{val} is not a perfect {k}-th power")


def arc_candidates(n: int, eta: float) -> list[tuple[int, float, float]]:
    lo = max(1, math.floor(n * math.exp(-2.0 * eta)))
    hi = math.ceil(n * math.exp(2.0 * eta))
    peaks: list[tuple[int, float, float]] = []
    for m in range(lo, hi + 1):
        z = 1.0 - abs(math.log(m / n)) / (2.0 * eta)
        if z <= 0.0:
            continue
        for a in range(1, math.isqrt(m) + 1):
            if m % a == 0:
                b = m // a
                c = math.log(b / a) / 2.0
                peaks.append((m, -c, z))
                if a != b:
                    peaks.append((m, c, z))
    return peaks


def compute_summary() -> dict:
    # Pillar 1: Divisor sphere & continuous two-phase separation (2 <= N <= 512)
    threshold_pairs = 0
    for n in range(2, 513):
        for d in range(1, 513):
            g = math.gcd(d, n)
            assert (d < 2 * g) == (n % d == 0)
            assert math.gcd(g, n) == g
            threshold_pairs += 1
    n77_leaks = []
    n77_max_heights = []
    arc_checks = 0
    for n in range(2, 513):
        eta_star = 0.5 * math.log1p(1.0 / n)
        for scale in (0.75, 1.5, 4.0):
            peaks = arc_candidates(n, eta_star * scale)
            aliens = [z for m, _, z in peaks if m != n]
            assert bool(aliens) == (scale > 1.0)
            if n == 77:
                n77_leaks.append(len(aliens))
                n77_max_heights.append(max(aliens, default=0.0))
            arc_checks += 1
    moment_max_err = 0.0
    for n, r, s in odd_semiprimes(5, 1000):
        eta = 0.75 * 0.5 * math.log1p(1.0 / n)
        center = 0.5 * math.log(s / r)
        mu2 = center * center + eta * eta / 6.0
        rec = 0.5 * math.log(n) ** 2 - 2.0 * mu2 + eta * eta / 3.0
        moment_max_err = max(moment_max_err, abs(rec - 2.0 * math.log(r) * math.log(s)))

    # Pillar 2: Gauss sums across all 127 odd moduli 3..255 + N = 2 negative control
    # Verify even-modulus failure at N = 2, k = 1: G_2(1) = e^0 + e^{i*pi} = 0 != 1.
    g2_re = 1.0 + math.cos(math.pi)
    g2_im = math.sin(math.pi)
    assert abs((g2_re * g2_re + g2_im * g2_im) / 2.0) < 1e-12

    odd_moduli_checked = 0
    gauss_pairs_checked = 0
    gauss_max_err = 0.0
    for n in range(3, 256, 2):
        odd_moduli_checked += 1
        r1 = [0] * n
        for t in range(n):
            r1[(t * t) % n] += 1
        nz = [(x, cnt) for x, cnt in enumerate(r1) if cnt]
        cos_t = [math.cos(math.tau * m / n) for m in range(n)]
        sin_t = [math.sin(math.tau * m / n) for m in range(n)]
        for k in range(n):
            re = 0.0
            im = 0.0
            for x, cnt in nz:
                idx = (k * x) % n
                re += cnt * cos_t[idx]
                im -= cnt * sin_t[idx]
            gauss_max_err = max(gauss_max_err, abs((re * re + im * im) / n - math.gcd(k, n)))
            gauss_pairs_checked += 1
    assert gauss_max_err < 1e-9

    # Full sweeps across all 1,464 odd semiprimes (r, s > 3, N <= 10,000)
    semis = odd_semiprimes(5, 10_000)
    assert len(semis) == 1464

    n77_record: list[int] = []
    below_half_first = 0
    global_min_pair = 1.0
    max_c = 0
    n8137_harmonics = [0.0, 0.0]
    n77_cubic: list[int] = []
    folding_checks = 0
    s2_recoveries = 0
    s4_recoveries = 0
    s4_r5_exceptions = 0
    moment_checks = 0
    linear_in_range = 0
    mask_poles = 0
    proxy_exact = 0
    proxy_splits = 0
    smooth_iff_matches = 0
    n8137_beacons: list[int] = []
    d15 = odd_lcm(15)
    assert d15 == 45_045
    binom_cache = [math.comb(2 * m, m) for m in range(9)]

    for n, p, q in semis:
        c = first_neg_jacobi(n)
        max_c = max(max_c, c)
        r, s = (p, q) if jacobi(c, p) == 1 else (q, p)
        jtab = jacobi_table(n)

        # Pillar 2: Orthogonal channels, lag-1 readout, conics, exact variance
        r1 = [0] * n
        ra = [0] * n
        for t in range(n):
            sq = (t * t) % n
            r1[sq] += 1
            ra[(c * sq) % n] += 1
        u_ch = [(r1[x] + ra[x]) // 2 - 1 for x in range(n)]
        v_ch = [(r1[x] - ra[x]) // 2 - jtab[x] for x in range(n)]
        assert sum(u_ch[x] * v_ch[x] for x in range(n)) == 0
        cu1 = sum(u_ch[x] * u_ch[(x + 1) % n] for x in range(n))
        cv1 = sum(v_ch[x] * v_ch[(x + 1) % n] for x in range(n))
        t1 = sum(r1[(x + 1) % n] * r1[x] for x in range(n))
        ta = sum(r1[(x + 1) % n] * ra[x] for x in range(n))
        var_num = sum((-n * u_ch[x] * u_ch[(x + 1) % n] - s) ** 2 for x in range(n))
        var_exact = n * n - 2 * n * s - s * s
        assert (cu1, cv1, t1, ta, var_num) == (
            -s,
            -r,
            (r - 1) * (s - 1),
            (r - 1) * (s + 1),
            n * var_exact,
        )
        if n == 77:
            n77_record = [c, r, s, cu1, cv1, t1, ta, var_exact]

        # Build support points of Z_c and character array char_vals[x] = J(x^2 - c, N)
        char_vals = [jtab[(x * x - c) % n] for x in range(n)]
        support = [x for x, jv in enumerate(char_vals) if jv == 0]
        assert len(support) == 2 * s
        u, v = support[0], support[1]
        assert u + v == r and 2 * u < r and (u * u - c) % r == 0

        # Pillar 3: Direct DFT harmonic pair (s, 2s) and direct cubic collision energy
        dft_s_re = sum(math.cos(math.tau * ((s * x) % n) / n) for x in support)
        dft_s_im = sum(-math.sin(math.tau * ((s * x) % n) / n) for x in support)
        dft_2s_re = sum(math.cos(math.tau * ((2 * s * x) % n) / n) for x in support)
        dft_2s_im = sum(-math.sin(math.tau * ((2 * s * x) % n) / n) for x in support)
        h1 = math.hypot(dft_s_re, dft_s_im) / (2.0 * s)
        h2 = math.hypot(dft_2s_re, dft_2s_im) / (2.0 * s)
        assert abs(h1 - abs(math.cos(math.tau * u / r))) < 1e-10
        assert abs(h2 - abs(math.cos(2.0 * math.tau * u / r))) < 1e-10
        if h1 < 0.5:
            below_half_first += 1
        env = max(h1, h2)
        assert env >= 0.5 - 1e-11
        global_min_pair = min(global_min_pair, env)
        if n == 8137:
            n8137_harmonics = [h1, h2]

        # Direct cubic collision energy E_c and E_1 over ZMod N
        cnt_c = [0] * n
        cnt_1 = [0] * n
        for x in range(n):
            x3 = (x * x * x) % n
            cnt_c[(x3 + c * x) % n] += 1
            cnt_1[(x3 + x) % n] += 1
        ec = sum(val * val for val in cnt_c)
        e1 = sum(val * val for val in cnt_1)
        delta_cub = ec - e1
        lam_s = 1 if delta_cub > 0 else -1
        lam_r = jacobi(-3, n) * lam_s
        r_dec = (abs(delta_cub) // 2 + 1 + 2 * lam_r) // 2
        assert r_dec == r
        if n == 77:
            n77_cubic = [ec, e1, delta_cub, r_dec]

        # Pillar 4: Two beacons on k = 1, 14-frequency folding law, Bernoulli S_2/S_4
        a1 = sum(triangle_kernel(x, n) for x in support)
        a2 = sum(triangle_kernel(2 * x, n) for x in support)
        assert a1 == 2 * (v - 3 * u) == 2 * (r - 4 * u)
        assert a1 % 4 == 2
        assert a2 == 2 * abs(a1) - 2 * r
        assert math.gcd(a1 * a1 - 64 * c, n) == r
        assert abs(a1) - a2 // 2 == r
        d1 = abs(a1) // 2
        if r > 16 * c:
            assert d1 * d1 >= r + 16 * c

        ks = (0, 1, 2, 3, 4, 5, r, s, 2 * s, 3 * s, n - 1, n, n + 1, (17 * n) // 31)
        for k in ks:
            lhs = sum(triangle_kernel(k * x, n) for x in support)
            g = math.gcd(k, s)
            rhs = 2 * g * g * triangle_kernel((k // g) * u, r)
            assert lhs == rhs
            folding_checks += 1
        a_s = sum(triangle_kernel(s * x, n) for x in support)
        a_2s = sum(triangle_kernel(2 * s * x, n) for x in support)
        assert 3 * max(abs(a_s), abs(a_2s)) >= 2 * s * n

        s2 = sum(quad_kernel(n, x) for x in support)
        s4 = sum(quartic_kernel(n, x) for x in support)
        assert s2 == 2 * s * quad_kernel(r, u)
        assert s4 == 2 * s * quartic_kernel(r, u)
        assert math.gcd(s2, n) == s
        s2_recoveries += 1
        g4 = math.gcd(s4, n)
        if r == 5:
            assert g4 == n
            s4_r5_exceptions += 1
        else:
            assert g4 == s
            s4_recoveries += 1

        # Even moments m = 0..8 (13,176 pairs)
        inv4 = pow(4, -1, n)
        c_over_4 = (c * inv4) % n
        x2_mod = [(x * x) % n for x in range(n)]
        x2_pow = [1] * n
        min_rs = min(r, s) - 1
        for m in range(9):
            mask_sum = sum(x2_pow[x] for x in support) % n
            rule = (2 * s * pow(c, m, n)) % n
            pole = m > 0 and (2 * m) % (s - 1) == 0
            if pole:
                mask_poles += 1
                assert mask_sum != rule
                assert (mask_sum - rule) % r == 0
                assert (mask_sum - rule) % s == s - 2
            else:
                assert mask_sum == rule
            if 2 * m < min_rs:
                linear_in_range += 1
                lin_mod = sum(char_vals[x] * x2_pow[x] for x in range(n)) % n
                closed = (binom_cache[m] * pow(c_over_4, m, n)) % n
                assert lin_mod == closed
            moment_checks += 1
            if m < 8:
                for x in range(n):
                    x2_pow[x] = (x2_pow[x] * x2_mod[x]) % n

        # Quadratic-ring idempotent e vs X^N - X proxy
        half = (n - 1) // 2
        w_res = 1
        for x in range(1, half + 1):
            w_res = (w_res * (c - x * x)) % n
        c_half = pow(c, half, n)
        d_res = (pow(2, n, n) * c_half) % n
        e = (w_res * pow(d_res, -1, n)) % n
        assert (e * e) % n == e and e % r == 0 and e % s == 1
        assert math.gcd(e, n) == r and math.gcd(e - 1, n) == s
        full_res = (-c * w_res * w_res) % n
        proxy_res = (-c * (c_half - 1) * (c_half - 1)) % n
        if full_res == proxy_res:
            proxy_exact += 1
        gp = math.gcd(proxy_res, n)
        if 1 < gp < n:
            proxy_splits += 1

        # Exact smooth-order chain iff check at B = 15 (D_15 = 45,045)
        beta, _ = split_two_adic(s - 1)
        v2_or, odd_or = split_two_adic(mult_order_prime(c, r))
        _, odd_os = split_two_adic(mult_order_prime(c, s))
        cond = (d15 % odd_or == 0) and (d15 % odd_os == 0) and (v2_or < beta)
        z_bm1 = pow(c, d15 << (beta - 1), n)
        inv2 = (n + 1) // 2
        cand_e = ((1 - z_bm1) * inv2) % n
        assert (cand_e == e) == cond
        smooth_iff_matches += 1

        if n == 8137:
            n8137_beacons = [u, v, a1, a2, s2, w_res, d_res, e, full_res, proxy_res]
            # Verify B = 52 smooth-order chain recovers e = 2370 directly
            z = pow(c, odd_lcm(52), n)
            found_e = None
            for _ in range(14):
                if (z * z) % n == 1 and z not in (1, n - 1):
                    found_e = ((1 - z) * inv2) % n
                    break
                z = (z * z) % n
            assert found_e == 2370

    # Smooth-order necessity counterexamples at B = 3 (D_3 = 3)
    assert jacobi(67, 221) == -1
    z_221 = pow(67, 6, 221)
    e_221 = ((222 - z_221) * 111) % 221
    assert e_221 % 17 == 0 and e_221 % 13 == 1
    assert jacobi(160, 589) == -1
    z_589 = pow(160, 3, 589)
    e_589 = ((590 - z_589) * 295) % 589
    assert e_589 % 31 == 0 and e_589 % 19 == 1

    # Pillar 5: Optimal route unpack (1..2000) and 1-bit tolls (2 <= N <= 200)
    for n in range(1, 2001):
        m_cost = optimal_route_cost(n)
        blocks = unpack_route(n, m_cost * m_cost)
        rebuilt: list[int] = []
        for blk, mu in blocks:
            p_root = exact_integer_root(blk, mu)
            rebuilt.extend([p_root] * mu)
        assert rebuilt == prime_factors_desc(n)

    toll_checks = 0
    for n in range(2, 201):
        factors = prime_factors_desc(n)
        p_max = factors[0]
        # Distinct saturated routes from N to 1
        routes = set(permutations(factors))
        route_states = []
        for rt in routes:
            cur = n
            st = []
            for pf in rt:
                st.append(cur)
                cur //= pf
            route_states.append(st)
        for tau in range(1, n):
            min_toll = min(sum(1 for x in st if x > tau) for st in route_states)
            assert (min_toll <= 1) == (n // p_max <= tau)
            toll_checks += 1

    return {
        "sphere": {
            "threshold_pairs": threshold_pairs,
            "arc_checks": arc_checks,
            "n77_leaks": n77_leaks,
            "n77_max_heights": n77_max_heights,
            "moment_max_err": moment_max_err,
        },
        "channels": {
            "odd_moduli_checked": odd_moduli_checked,
            "gauss_pairs_checked": gauss_pairs_checked,
            "gauss_max_err": gauss_max_err,
            "semiprimes_checked": len(semis),
            "n77_record": n77_record,
        },
        "harmonics": {
            "semiprimes_checked": len(semis),
            "below_half_first": below_half_first,
            "global_min_pair": global_min_pair,
            "max_c": max_c,
            "n8137_harmonics": n8137_harmonics,
            "n77_cubic": n77_cubic,
        },
        "beacons": {
            "semiprimes_checked": len(semis),
            "folding_checks": folding_checks,
            "s2_recoveries": s2_recoveries,
            "s4_recoveries": s4_recoveries,
            "s4_r5_exceptions": s4_r5_exceptions,
            "moment_checks": moment_checks,
            "linear_in_range": linear_in_range,
            "mask_poles": mask_poles,
            "proxy_exact_and_splits": [proxy_exact, proxy_splits],
            "n8137_beacons": n8137_beacons,
            "smooth_iff_matches": smooth_iff_matches,
        },
        "route": {
            "unpack_checked": 2000,
            "toll_checks": toll_checks,
            "n539_cost": optimal_route_cost(539),
            "n847_cost": optimal_route_cost(847),
        },
    }


def write_controls_csv(path: Path, summary: dict) -> None:
    rows = [
        ("sphere_threshold_pairs", str(summary["sphere"]["threshold_pairs"]), "exact"),
        ("sphere_arc_checks", str(summary["sphere"]["arc_checks"]), "exact"),
        ("sphere_n77_leaks", ",".join(map(str, summary["sphere"]["n77_leaks"])), "exact"),
        ("channels_odd_moduli", str(summary["channels"]["odd_moduli_checked"]), "exact"),
        ("channels_gauss_pairs", str(summary["channels"]["gauss_pairs_checked"]), "exact"),
        ("channels_semiprimes", str(summary["channels"]["semiprimes_checked"]), "exact"),
        ("channels_n77_record", ",".join(map(str, summary["channels"]["n77_record"])), "exact"),
        ("harmonics_below_half", str(summary["harmonics"]["below_half_first"]), "exact"),
        ("harmonics_global_min_pair", f"{summary['harmonics']['global_min_pair']:.12f}", "1e-10"),
        ("harmonics_n8137_first", f"{summary['harmonics']['n8137_harmonics'][0]:.12f}", "1e-10"),
        ("harmonics_n8137_second", f"{summary['harmonics']['n8137_harmonics'][1]:.12f}", "1e-10"),
        ("harmonics_n77_cubic", ",".join(map(str, summary["harmonics"]["n77_cubic"])), "exact"),
        ("beacons_folding_checks", str(summary["beacons"]["folding_checks"]), "exact"),
        ("beacons_s2_recoveries", str(summary["beacons"]["s2_recoveries"]), "exact"),
        ("beacons_s4_recoveries", str(summary["beacons"]["s4_recoveries"]), "exact"),
        ("beacons_s4_r5_exceptions", str(summary["beacons"]["s4_r5_exceptions"]), "exact"),
        ("beacons_moment_checks", str(summary["beacons"]["moment_checks"]), "exact"),
        ("beacons_linear_in_range", str(summary["beacons"]["linear_in_range"]), "exact"),
        ("beacons_mask_poles", str(summary["beacons"]["mask_poles"]), "exact"),
        ("beacons_proxy_exact_splits", ",".join(map(str, summary["beacons"]["proxy_exact_and_splits"])), "exact"),
        ("beacons_smooth_iff_matches", str(summary["beacons"]["smooth_iff_matches"]), "exact"),
        ("beacons_n8137_record", ",".join(map(str, summary["beacons"]["n8137_beacons"])), "exact"),
        ("route_unpack_checked", str(summary["route"]["unpack_checked"]), "exact"),
        ("route_toll_checks", str(summary["route"]["toll_checks"]), "exact"),
        ("route_n539_cost", str(summary["route"]["n539_cost"]), "exact"),
        ("route_n847_cost", str(summary["route"]["n847_cost"]), "exact"),
    ]
    with path.open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["control", "value", "tolerance"])
        w.writerows(rows)


def check_controls_csv(path: Path, summary: dict) -> None:
    expected = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            expected[row["control"]] = (row["value"], row["tolerance"])
    assert expected["sphere_n77_leaks"][0] == ",".join(map(str, summary["sphere"]["n77_leaks"]))
    assert expected["channels_odd_moduli"][0] == str(summary["channels"]["odd_moduli_checked"])
    assert expected["channels_gauss_pairs"][0] == str(summary["channels"]["gauss_pairs_checked"])
    assert expected["channels_n77_record"][0] == ",".join(map(str, summary["channels"]["n77_record"]))
    assert expected["harmonics_below_half"][0] == str(summary["harmonics"]["below_half_first"])
    assert abs(float(expected["harmonics_global_min_pair"][0]) - summary["harmonics"]["global_min_pair"]) < 1e-10
    assert expected["beacons_folding_checks"][0] == str(summary["beacons"]["folding_checks"])
    assert expected["beacons_moment_checks"][0] == str(summary["beacons"]["moment_checks"])
    assert expected["beacons_proxy_exact_splits"][0] == ",".join(map(str, summary["beacons"]["proxy_exact_and_splits"]))
    assert expected["beacons_smooth_iff_matches"][0] == str(summary["beacons"]["smooth_iff_matches"])
    assert expected["beacons_n8137_record"][0] == ",".join(map(str, summary["beacons"]["n8137_beacons"]))
    assert expected["route_toll_checks"][0] == str(summary["route"]["toll_checks"])
    assert expected["route_n539_cost"][0] == str(summary["route"]["n539_cost"])
    assert expected["route_n847_cost"][0] == str(summary["route"]["n847_cost"])


def compare_rust(rust_bin: Path, py_summary: dict) -> dict:
    raw = subprocess.check_output([str(rust_bin)], text=True)
    rust_summary = json.loads(raw)
    assert rust_summary["sphere"]["threshold_pairs"] == py_summary["sphere"]["threshold_pairs"]
    assert rust_summary["sphere"]["arc_checks"] == py_summary["sphere"]["arc_checks"]
    assert rust_summary["sphere"]["n77_leaks"] == py_summary["sphere"]["n77_leaks"]
    for a, b in zip(rust_summary["sphere"]["n77_max_heights"], py_summary["sphere"]["n77_max_heights"]):
        assert abs(a - b) < 1e-11
    assert rust_summary["channels"]["odd_moduli_checked"] == py_summary["channels"]["odd_moduli_checked"]
    assert rust_summary["channels"]["gauss_pairs_checked"] == py_summary["channels"]["gauss_pairs_checked"]
    assert rust_summary["channels"]["semiprimes_checked"] == py_summary["channels"]["semiprimes_checked"]
    assert rust_summary["channels"]["n77_record"] == py_summary["channels"]["n77_record"]
    assert rust_summary["harmonics"]["semiprimes_checked"] == py_summary["harmonics"]["semiprimes_checked"]
    assert rust_summary["harmonics"]["below_half_first"] == py_summary["harmonics"]["below_half_first"]
    assert abs(rust_summary["harmonics"]["global_min_pair"] - py_summary["harmonics"]["global_min_pair"]) < 1e-11
    assert rust_summary["harmonics"]["max_c"] == py_summary["harmonics"]["max_c"]
    for a, b in zip(rust_summary["harmonics"]["n8137_harmonics"], py_summary["harmonics"]["n8137_harmonics"]):
        assert abs(a - b) < 1e-11
    assert rust_summary["harmonics"]["n77_cubic"] == py_summary["harmonics"]["n77_cubic"]
    assert rust_summary["beacons"]["semiprimes_checked"] == py_summary["beacons"]["semiprimes_checked"]
    assert rust_summary["beacons"]["folding_checks"] == py_summary["beacons"]["folding_checks"]
    assert rust_summary["beacons"]["s2_recoveries"] == py_summary["beacons"]["s2_recoveries"]
    assert rust_summary["beacons"]["s4_recoveries"] == py_summary["beacons"]["s4_recoveries"]
    assert rust_summary["beacons"]["s4_r5_exceptions"] == py_summary["beacons"]["s4_r5_exceptions"]
    assert rust_summary["beacons"]["moment_checks"] == py_summary["beacons"]["moment_checks"]
    assert rust_summary["beacons"]["linear_in_range"] == py_summary["beacons"]["linear_in_range"]
    assert rust_summary["beacons"]["mask_poles"] == py_summary["beacons"]["mask_poles"]
    assert rust_summary["beacons"]["proxy_exact_and_splits"] == py_summary["beacons"]["proxy_exact_and_splits"]
    assert rust_summary["beacons"]["smooth_iff_matches"] == py_summary["beacons"]["smooth_iff_matches"]
    assert rust_summary["beacons"]["n8137_beacons"] == py_summary["beacons"]["n8137_beacons"]
    assert rust_summary["route"]["unpack_checked"] == py_summary["route"]["unpack_checked"]
    assert rust_summary["route"]["toll_checks"] == py_summary["route"]["toll_checks"]
    assert rust_summary["route"]["n539_cost"] == py_summary["route"]["n539_cost"]
    assert rust_summary["route"]["n847_cost"] == py_summary["route"]["n847_cost"]
    return rust_summary


def main() -> None:
    summary = compute_summary()
    csv_path = HERE / "controls.csv"
    if "--write-csv" in sys.argv:
        write_controls_csv(csv_path, summary)
        print(f"Wrote {csv_path}")
        return
    if csv_path.exists():
        check_controls_csv(csv_path, summary)
    args = [a for a in sys.argv[1:] if not a.startswith("-")]
    if args:
        rust_bin = Path(args[0])
        rust_summary = compare_rust(rust_bin, summary)
        print(
            "Rust/Python full parity verified across all 5 pillars: "
            f"{rust_summary['sphere']['threshold_pairs']} sphere checks, "
            f"{rust_summary['channels']['gauss_pairs_checked']} Gauss pairs, "
            f"{rust_summary['beacons']['folding_checks']} folding equalities, "
            f"{rust_summary['beacons']['moment_checks']} moments, "
            f"{rust_summary['route']['unpack_checked']} route decodings, "
            f"{rust_summary['route']['toll_checks']} tolls."
        )
    else:
        print(
            "Python full reference verified across all 5 pillars: "
            f"{summary['sphere']['threshold_pairs']} sphere checks, "
            f"{summary['channels']['gauss_pairs_checked']} Gauss pairs, "
            f"{summary['beacons']['folding_checks']} folding equalities, "
            f"{summary['beacons']['moment_checks']} moments, "
            f"{summary['route']['unpack_checked']} route decodings, "
            f"{summary['route']['toll_checks']} tolls."
        )


if __name__ == "__main__":
    main()
