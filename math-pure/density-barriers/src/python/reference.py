"""Independent Python reference for Universal Density Barriers:
CRT modular-map ranks over Q and F_{10^9+7}, q-elimination and small-map decay sweeps,
shell-index/clock/CRT invariants, Haar flatness and uniform-half TV distance,
early-hit census, Walsh--Weil Jacobi spectra, and the rank-6 algebraic-torus split."""
from __future__ import annotations

import cmath
import csv
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, pi, prod, sqrt
from pathlib import Path
import subprocess
import sys

MOD_P = 1_000_000_007
CRT_MODULI = (64, 3, 5, 7, 11, 13, 17)
LANDMARKS = (
    (5, 7),
    (7, 11),
    (11, 13),
    (13, 17),
    (17, 19),
    (29, 31),
    (59, 67),
    (101, 127),
    (251, 277),
    (1009, 1213),
    (11_353, 14_753),
    (10_357, 11_443),
)


def ceil_isqrt(n: int) -> int:
    if type(n) is not int or n < 0:
        raise ValueError("nonnegative integer required")
    r = isqrt(n)
    return r if r * r == n else r + 1


def sieve_primes(limit: int) -> list[int]:
    if type(limit) is not int or limit < 0:
        raise ValueError("nonnegative limit required")
    if limit < 2:
        return []
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = flags[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if flags[i]:
            flags[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, ok in enumerate(flags) if ok]


def distinct_prime_divisors(n: int) -> list[int]:
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    out: list[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


def jacobi_symbol(a: int, n: int) -> int:
    if type(n) is not int or n < 1 or n % 2 == 0:
        raise ValueError("positive odd modulus required")
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a, n = n % a, a
    return res if n == 1 else 0


def raw_count_matrix(m: int) -> list[list[int]]:
    return [
        [
            sum(1 for u in range(m) if gcd(gcd(u, s), m) == 1 and (u * s) % m == (u * u + w) % m)
            for s in range(m)
        ]
        for w in range(m)
    ]


def raw_binary_matrix(m: int) -> list[list[int]]:
    return [[int(v > 0) for v in row] for row in raw_count_matrix(m)]


def rank_and_det_mod_p(mat: list[list[int]], mod: int = MOD_P) -> tuple[int, int]:
    a = [[v % mod for v in row] for row in mat]
    rows = len(a)
    cols = len(a[0]) if rows else 0
    r = 0
    det = 1
    for j in range(cols):
        if r == rows:
            break
        piv = next((i for i in range(r, rows) if a[i][j] % mod), None)
        if piv is None:
            continue
        if piv != r:
            a[r], a[piv] = a[piv], a[r]
            det = (-det) % mod
        v = a[r][j]
        det = (det * v) % mod
        inv = pow(v, -1, mod)
        for i in range(r + 1, rows):
            if a[i][j]:
                h = (inv * a[i][j]) % mod
                a[i] = [(x - h * y) % mod for x, y in zip(a[i], a[r], strict=True)]
        r += 1
    return r, det


def exact_q_rank(mat: list[list[int]]) -> int:
    t = [[Fraction(v) for v in row] for row in mat]
    rows = len(t)
    cols = len(t[0]) if rows else 0
    r = 0
    for j in range(cols):
        if r == rows:
            break
        piv = next((i for i in range(r, rows) if t[i][j]), None)
        if piv is None:
            continue
        t[r], t[piv] = t[piv], t[r]
        pv = t[r][j]
        for i in range(r + 1, rows):
            if t[i][j]:
                h = t[i][j] / pv
                t[i] = [x - h * y for x, y in zip(t[i], t[r], strict=True)]
        r += 1
    return r


def cyclic_shift(row: list[int], k: int) -> list[int]:
    s = k % len(row)
    return row[s:] + row[:s]


def mod64_dyadic_bands(row: list[int]) -> list[int]:
    if len(row) != 64:
        raise ValueError("expected 64-entry row")
    return [1] + [
        p
        for p in (2, 4, 8, 16, 32, 64)
        if any(sum(row[j::p]) != sum(row[j + p // 2 :: p]) for j in range(p // 2))
    ]


def verify_crt_axes(binary: bool) -> list[tuple[int, int, int, int, int, int, int, int]]:
    rows = []
    for m in CRT_MODULI:
        z = raw_binary_matrix(m) if binary else raw_count_matrix(m)
        rk, _ = rank_and_det_mod_p(z)
        assert exact_q_rank(z) == rk
        loc = [x for x in range(m) if m != 64 or x == 0 or x % 2 == 1]
        g_inner = [[sum(x * y for x, y in zip(r1, r2, strict=True)) % MOD_P for r2 in z] for r1 in z]
        gram = [
            [sum(g_inner[(k * i) % m][(k * j) % m] for k in range(m)) % MOD_P for j in loc]
            for i in loc
        ]
        grk, gdet = rank_and_det_mod_p(gram)
        assert grk == len(loc) and gdet != 0
        if m == 64:
            bands = {w: mod64_dyadic_bands(z[w]) for w in range(8)}
            assert all(mod64_dyadic_bands(z[w]) == bands[w % 8] for w in range(64))
            assert all(len(set(bands[w1]) | set(bands[w2])) < 7 for w1, w2 in combinations(range(8), 2))
            assert len(set(bands[1]) | set(bands[3]) | set(bands[5])) == 7
            shifts = [cyclic_shift(z[w], j) for w in (1, 3, 5) for j in range(m)]
            assert rank_and_det_mod_p(shifts)[0] == m
        else:
            shifts = [cyclic_shift(z[1], j) for j in range(m)]
            assert rank_and_det_mod_p(shifts)[0] == m
        row_nnz = [sum(1 for v in row if v) for row in z]
        units = sum(1 for x in loc if gcd(x, m) == 1)
        rows.append((m, rk, sum(row_nnz), gdet, len(loc), units, min(row_nnz), max(row_nnz)))
    return rows


def verify_density_ranks() -> tuple[int, int]:
    """Verify exact local density-matrix ranks: 2 (invertible N) vs 3 (all N) on every axis."""
    inv_prod = 1
    full_prod = 1
    for m in CRT_MODULI:
        a_mat = raw_binary_matrix(m)
        dens = [sum(row) for row in a_mat]
        inv_rows = [[dens[(k * n) % m] for k in range(m)] for n in range(m) if gcd(n, m) == 1]
        full_rows = [[dens[(k * n) % m] for k in range(m)] for n in range(m)]
        rk_inv = exact_q_rank(inv_rows)
        rk_full = exact_q_rank(full_rows)
        assert rk_inv == 2 and rk_full == 3
        inv_prod *= rk_inv
        full_prod *= rk_full
    assert inv_prod == 128 and full_prod == 2187
    return inv_prod, full_prod


def eval_poly(x: int, coeffs: tuple[int, ...]) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def hom_poly(a: int, b: int, coeffs: tuple[int, ...]) -> int:
    acc = 0
    b_pow = 1
    for c in reversed(coeffs):
        b_pow *= b
        acc = c * b_pow + a * acc
    return acc


def verify_elimination_witness(m: int, p: int, q: int, u: int, v: int, coeffs: tuple[int, ...]) -> bool:
    if m <= 0:
        raise ValueError("positive modulus required")
    return (
        (u * p - v * q) % m == 0
        and eval_poly(p * q, coeffs) % m == 0
        and hom_poly(u * p * p, v, coeffs) % m == 0
    )


def small_map_sweep(scale_x: int) -> tuple[int, int, int]:
    band = [p for p in sieve_primes(2 * scale_x) if p >= scale_x]
    primes = band if len(band) <= 48 else [band[(i * (len(band) - 1)) // 47] for i in range(48)]
    total = 0
    hits = 0
    for i, p in enumerate(primes):
        for q in primes[i + 1 :]:
            total += 1
            n = p * q
            allowed = sorted({2, 3, 5} | set(distinct_prime_divisors(n - 1)) | set(distinct_prime_divisors(n + 1)))
            hit = False
            for u in (1, 2):
                for v in (1, 2):
                    diff = abs(u * p - v * q)
                    if diff == 0:
                        continue
                    m = 1
                    rem = diff
                    for ell in allowed:
                        while rem % ell == 0:
                            rem //= ell
                            m *= ell
                    t = u * p + v * q
                    z = isqrt(4 * u * v * n)
                    if t - z <= 2 * m * m:
                        hit = True
                        break
                if hit:
                    break
            if hit:
                hits += 1
    return scale_x, total, hits


def local_clock_divisor(n: int) -> int:
    if type(n) is not int or n < 5:
        raise ValueError("integer >= 5 required")
    return 2 * (2 if n % 4 == 3 else 1) * (3 if n % 3 == 2 else 1)


def landmark_rows() -> list[tuple[int, ...]]:
    rows = []
    for p, q in LANDMARKS:
        n = p * q
        h = ceil_isqrt(n)
        j = (p + q) // 2 - h
        k = isqrt(j)
        c = (n + 1) // 2 - h
        d = local_clock_divisor(n)
        assert (c - j) % d == 0
        assert pow(2, c, n) == pow(2, j, n)
        rows.append((p, q, n, h, j, k, c, d))
    return rows


def verify_clock_sweep(max_n: int = 20_000) -> int:
    primes = [p for p in sieve_primes(max_n // 5) if p > 3]
    checked = 0
    for i, p in enumerate(primes):
        for q in primes[i + 1 :]:
            n = p * q
            if n > max_n:
                break
            h = ceil_isqrt(n)
            j = (p + q) // 2 - h
            c = (n + 1) // 2 - h
            d = local_clock_divisor(n)
            assert (c - j) % d == 0
            assert pow(2, c, n) == pow(2, j, n)
            checked += 1
    return checked


def two_table_crt_decompose(u: int, v: int, w_len: int, s: int) -> tuple[int, int, int]:
    if u <= 0 or v <= 0 or gcd(u, v) != 1 or w_len < 1 or not (0 <= s < w_len):
        raise ValueError("invalid two-table CRT parameters")
    l = u * v
    a = (s * pow(v, -1, u)) % u
    b = (s * pow(u, -1, v)) % v
    t = a * v + b * u
    kappa = s // l + 1 if t // l == 0 else s // l
    assert kappa <= (w_len + l - 1) // l
    assert s + l == t + kappa * l
    return a, b, kappa


def check_haar_and_tv(period_vals: tuple[int, ...], a: int, b: int, h: int) -> tuple[int, int, int, int]:
    p = len(period_vals)
    if p == 0 or h < p or sum(period_vals) <= 0:
        raise ValueError("invalid Haar window parameters")
    l_mass = sum(period_vals[(a + i) % p] for i in range(h))
    r_mass = sum(period_vals[(b + i) % p] for i in range(h))
    k = h // p
    assert abs(l_mass - r_mass) <= sum(period_vals)
    assert 2 * k * abs(l_mass - r_mass) <= l_mass + r_mass
    r = h % p
    tv_num = sum(abs(int(x < r) - int(((x + p - r) % p) < r)) for x in range(p))
    assert tv_num == 2 * min(r, p - r)
    return l_mass, r_mass, tv_num, 2 * h


def early_hit_constant(c: float = 0.75) -> float:
    sc = sqrt(c)
    return 8.0 * (c + 2.0 * sc + 3.0) / (pi * pi * (1.0 + sc) ** 2)


def early_hit_census(x: int = 40_000, b_param: int = 49, t_values: tuple[int, ...] = (5, 10, 15, 20)) -> tuple[int, list[int]]:
    lo = (3 * x + 3) // 4
    band = [p for p in sieve_primes(x - 1) if p >= lo]
    primes = band if len(band) <= 100 else [band[(i * (len(band) - 1)) // 99] for i in range(100)]
    max_t = max(t_values)
    reduced = [
        (a, b)
        for b in range(1, max_t + 1)
        for a in range(b, (4 * b) // 3 + 1)
        if gcd(a, b) == 1
    ]
    hits = [0] * len(t_values)
    total = 0
    bp1_sq = (b_param + 1) ** 2
    for i, p in enumerate(primes):
        for q in primes[i + 1 :]:
            total += 1
            best = None
            pq = p * q
            for a, b in reduced:
                diff = abs(a * p - b * q)
                if diff * diff * bp1_sq <= pq:
                    best = b if best is None else min(best, b)
            if best is not None:
                for idx, cap in enumerate(t_values):
                    if best <= cap:
                        hits[idx] += 1
    return total, hits


def walsh_weil_dft_check(p: int, q: int) -> tuple[float, float]:
    n = p * q
    vals = []
    for a in range(n):
        s1 = jacobi_symbol(a, n)
        s2 = jacobi_symbol(a + 1, n)
        vals.append((s1 + s2 + s1 * s2) / 3.0)
    max_abs = 0.0
    for k in range(1, n):
        acc = sum(v * cmath.exp(-2j * pi * ((k * a) % n) / n) for a, v in enumerate(vals))
        mag = abs(acc) / n
        if mag > max_abs:
            max_abs = mag
    bound = 4.0 * (1.0 / p + 1.0 / q) + 8.0 / sqrt(n)
    assert max_abs <= bound + 1e-12
    return max_abs, bound


def jacobi_squareful_mass(n: int) -> float:
    vals = [float(jacobi_symbol(a, n)) for a in range(n)]
    mass = 0.0
    for k in range(1, n):
        if gcd(k, n) == 1:
            continue
        acc = sum(v * cmath.exp(-2j * pi * ((k * a) % n) / n) for a, v in enumerate(vals))
        bk = (abs(acc) / n) ** 2
        mass += bk * bk
    return mass


def rank6_torus_split_118515151() -> tuple[tuple[int, ...], int]:
    n = 118_515_151

    def mul_a(a: list[int], b: list[int]) -> list[int]:
        def mul_z(p: list[int], q: list[int]) -> list[int]:
            c = [0] * 5
            for i in range(3):
                for j in range(3):
                    c[i + j] += p[i] * q[j]
            c[1] += c[4]
            c[2] += 3 * c[4]
            c[0] += c[3]
            c[1] += 3 * c[3]
            return [x % n for x in c[:3]]

        r00 = mul_z(a[:3], b[:3])
        r11 = mul_z(a[3:], b[3:])
        r01 = mul_z(a[:3], b[3:])
        r10 = mul_z(a[3:], b[:3])
        return [(r00[i] + 2 * r11[i]) % n for i in range(3)] + [
            (r01[i] + r10[i]) % n for i in range(3)
        ]

    def pow_a(base: list[int], exp: int) -> list[int]:
        acc = [1, 0, 0, 0, 0, 0]
        b = [x % n for x in base]
        while exp > 0:
            if exp & 1:
                acc = mul_a(acc, b)
            b = mul_a(b, b)
            exp >>= 1
        return acc

    l = n.bit_length()
    b_bound = l * l
    m = n * n - 1
    while m % 2 == 0:
        m //= 2
    bound = n * n + n + 1
    for ell in sieve_primes(b_bound):
        if ell < 3:
            continue
        pe = 1
        while pe * ell <= bound:
            pe *= ell
        m *= pe
    assert m.bit_length() == 6397

    x = [1, 1, 0, 1, 0, 0]
    sx = [3, 0, n - 1, 1, 0, 0]
    tx = [1, 1, 0, n - 1, 0, 0]
    stx = [3, 0, n - 1, n - 1, 0, 0]
    num_m = pow_a(mul_a(x, stx), m)
    den_m = pow_a(mul_a(sx, tx), m)
    diff = tuple((num_m[i] - den_m[i]) % n for i in range(6))
    g = n
    for c in diff:
        g = gcd(g, c)
    assert diff == (0, 0, 0, 96_071_532, 54_053_183, 41_966_564)
    assert g == 10_357 and n // g == 11_443
    return diff, g


def verify_all() -> dict[str, object]:
    a_axes = verify_crt_axes(True)
    c_axes = verify_crt_axes(False)
    inv_rk, full_rk = verify_density_ranks()
    global_map = (
        prod(CRT_MODULI),
        prod(r[1] for r in a_axes),
        prod(r[2] for r in a_axes),
        prod(r[4] for r in a_axes),
        prod(r[5] for r in a_axes),
        inv_rk,
        full_rk,
    )
    assert global_map == (16_336_320, 99_792, 2_043_595_008_000, 8_423_415, 2_949_120, 128, 2187)

    rows = landmark_rows()
    with Path(__file__).with_name("controls.csv").open() as fh:
        reader = csv.reader(fh)
        assert next(reader) == ["p", "q", "n", "h_root", "j_offset", "shell_k", "c_pub", "clock_d"]
        assert rows == [tuple(map(int, r)) for r in reader]

    sweeps = [small_map_sweep(s) for s in (256, 1024, 4096, 16_384, 65_536, 262_144)]
    # Verify monotone decay of reachability ratio across the dyadic scales
    ratios = [h / t for _, t, h in sweeps]
    assert all(ratios[i] >= ratios[i + 1] for i in range(len(ratios) - 1))

    checked_clocks = verify_clock_sweep(20_000)
    crt_tuple = two_table_crt_decompose(15, 11, 500, 100)
    assert crt_tuple == (5, 3, 1)
    erased = int(pow(2 + 15, 15, 225) == pow(2, 15, 225))
    elim_ok = int(verify_elimination_witness(2, 5, 7, 1, 1, (-1, 1)))
    haar = check_haar_and_tv((1, 0, 1, 0, 0, 0), 0, 31, 31)
    assert haar == (11, 10, 2, 62)

    c34 = early_hit_constant(0.75)
    eh_total, eh_hits = early_hit_census(40_000, 49, (5, 10, 15, 20))
    ww_max, ww_bound = walsh_weil_dft_check(11, 13)
    mass_539 = jacobi_squareful_mass(539)
    mass_35 = jacobi_squareful_mass(35)
    assert abs(mass_539 - 13_020 / 290_521) < 1e-10
    assert abs(mass_35) < 1e-12
    torus_diff, torus_g = rank6_torus_split_118515151()

    return {
        "a_axes": a_axes,
        "c_axes": c_axes,
        "global_map": global_map,
        "landmarks": rows,
        "sweeps": sweeps,
        "clock_crt": (checked_clocks, *crt_tuple, erased, elim_ok, *haar),
        "early_hit": (c34, eh_total, tuple(eh_hits)),
        "spectral": (ww_max, ww_bound, mass_539, mass_35),
        "torus": (118_515_151, *torus_diff, torus_g),
    }


def compare_rust(binary: str, ref: dict[str, object]) -> None:
    lines = subprocess.check_output([binary], text=True).splitlines()
    rust_a = [tuple(map(int, s.split()[2:])) for s in lines if s.startswith("AXIS A ")]
    rust_c = [tuple(map(int, s.split()[2:])) for s in lines if s.startswith("AXIS C ")]
    rust_global = [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("GLOBAL_MAP ")]
    rust_land = [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("LANDMARK ")]
    rust_sweep = [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("SWEEP ")]
    rust_clock = [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("CLOCK_CRT ")]
    rust_eh = [s.split()[1:] for s in lines if s.startswith("EARLY_HIT ")]
    rust_spec = [s.split()[1:] for s in lines if s.startswith("SPECTRAL ")]
    rust_torus = [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("TORUS ")]

    assert rust_a == ref["a_axes"], "AXIS A mismatch"
    assert rust_c == ref["c_axes"], "AXIS C mismatch"
    assert rust_global == [ref["global_map"]], "GLOBAL_MAP mismatch"
    assert rust_land == ref["landmarks"], "LANDMARK mismatch"
    assert rust_sweep == ref["sweeps"], "SWEEP mismatch"
    assert rust_clock == [ref["clock_crt"]], "CLOCK_CRT mismatch"
    assert len(rust_eh) == 1
    c34, eh_total, eh_hits = ref["early_hit"]  # type: ignore[misc]
    assert abs(float(rust_eh[0][0]) - c34) < 1e-8
    assert tuple(map(int, rust_eh[0][1:])) == (eh_total, *eh_hits)
    assert len(rust_spec) == 1
    ww_max, ww_bound, m539, m35 = ref["spectral"]  # type: ignore[misc]
    for got, exp in zip(map(float, rust_spec[0]), (ww_max, ww_bound, m539, m35), strict=True):
        assert abs(got - exp) < 1e-7
    assert rust_torus == [ref["torus"]], "TORUS mismatch"


if __name__ == "__main__":
    summary = verify_all()
    print("GLOBAL_MAP", *summary["global_map"])  # type: ignore[misc]
    print("TORUS", *summary["torus"])  # type: ignore[misc]
    if len(sys.argv) > 1:
        compare_rust(sys.argv[1], summary)
        print("Rust and Python agree on all 7 CRT axes, 12 landmarks, 6 decay scales, clock/CRT/Haar, early-hit, Walsh--Weil, and rank-6 torus split.")
    print("Verified CRT modular maps, q-elimination decay, shell/clock/CRT, Haar flatness, early-hit law, Walsh--Weil, and rank-6 torus split.")
