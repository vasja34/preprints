//! Independent zero-dependency Rust controls for:
//! **Breaking Linear Cache Barriers: Nonlinear Sliding Counters, Dual Phase Filters,
//! and Montgomery Content for Integer Factorization in an Absolute Shtuka**.
//!
//! Covers all four theorem families (T1–T4) and all eight primary worked witnesses (W1–W8):
//! 1. Monotone binomial-GCD threshold vs. boundary rebounds (`N = 85`, sweep `2 <= N <= 256`).
//! 2. Offline separable linear cache rank (`k + 1`) vs. `O(1)`-state nonlinear sliding counter.
//! 3. Finite-precision Kempner Newton shift closure (`d(2^8), d(2^16), d(3^9)`) and cycle
//!    edge-union enumeration (`U_3..U_20` brute-force vs. recurrence, plus `U_79`).
//! 4. Close-square corridor (`N = 1,891` hit, `N = 114,189,877` 756-cell miss, balanced sweep).
//! 5. 2-adic address tree, Steinfeld–Zheng lost-bit separation (`N = 183,641`, `N = 2,993`,
//!    and semiprime sweep), and parity-shifted recovery.
//! 6. Dual phase filters (half-sum multiplicative clock + norm-1 quadratic-algebra phase,
//!    4-vs.-2 trace peaks on `N = 3,569` and sweep, Haar-orthogonal density tower, and
//!    carry-ordered lifted two-table band factorizer).
//! 7. Montgomery differential-addition content across all 24 curves / 2,880 exact pairs,
//!    one-endpoint two-contents witness `10y^2 = x^3 + x` at `ell = 11`, and horizon-permutation
//!    / quotient-fiber controls.

pub mod bigint;

use std::collections::HashMap;

use bigint::{BigInt, BigRat};

/// Exact Euclidean greatest common divisor for `u128`.
#[must_use]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Exact integer square root `floor(sqrt(n))` for `u128`.
#[must_use]
pub fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros()).div_ceil(2);
    let mut x = 1u128 << shift;
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

/// Exact ceiling integer square root `ceil(sqrt(n))` for `n >= 1`.
#[must_use]
pub fn ceil_isqrt_u128(n: u128) -> u128 {
    if n == 0 { 0 } else { isqrt_u128(n - 1) + 1 }
}

/// Smallest prime factor of `n >= 2` (`n` if prime).
#[must_use]
pub fn min_fac(n: u128) -> u128 {
    if n <= 1 {
        return n;
    }
    if n.is_multiple_of(2) {
        return 2;
    }
    let mut d = 3u128;
    while d * d <= n {
        if n.is_multiple_of(d) {
            return d;
        }
        d += 2;
    }
    n
}

/// Deterministic trial-division primality test for small and medium `u64` inputs.
#[must_use]
pub fn is_prime_u64(n: u64) -> bool {
    n >= 2 && min_fac(u128::from(n)) == u128::from(n)
}

/// Modular multiplication `(a * b) % m` safe for `m < 2^64`.
#[must_use]
pub fn mul_mod(a: u128, b: u128, m: u128) -> u128 {
    ((a % m) * (b % m)) % m
}

/// Binary modular exponentiation `base^exp % m` for `m < 2^64`.
#[must_use]
pub fn pow_mod(mut base: u128, mut exp: u128, m: u128) -> u128 {
    if m == 1 {
        return 0;
    }
    let mut acc = 1u128;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod(acc, base, m);
        }
        base = mul_mod(base, base, m);
        exp >>= 1;
    }
    acc
}

/// Modular inverse of `a` modulo `m` when `gcd(a, m) = 1`.
#[must_use]
pub fn mod_inv(a: i128, m: i128) -> Option<u128> {
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m, a.rem_euclid(m));
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    if r != 1 {
        return None;
    }
    Some(t.rem_euclid(m) as u128)
}

/// Exact Jacobi symbol `(a / n)` for odd `n > 0`.
#[must_use]
pub fn jacobi(mut a: i128, mut n: i128) -> i32 {
    assert!(n > 0 && n % 2 == 1, "Jacobi requires positive odd modulus");
    a = a.rem_euclid(n);
    let mut result = 1i32;
    while a != 0 {
        while a % 2 == 0 {
            a /= 2;
            let r = n % 8;
            if r == 3 || r == 5 {
                result = -result;
            }
        }
        std::mem::swap(&mut a, &mut n);
        if a % 4 == 3 && n % 4 == 3 {
            result = -result;
        }
        a %= n;
    }
    if n == 1 { result } else { 0 }
}

/// Exact binomial coefficient `C(n, k)` using `BigInt`.
#[must_use]
pub fn binomial_big(n: u32, k: u32) -> BigInt {
    if k > n {
        return BigInt::zero();
    }
    let k = k.min(n - k);
    let mut acc = BigInt::one();
    for i in 1..=k {
        let num = BigInt::from_u64(u64::from(n - k + i));
        let den = BigInt::from_u64(u64::from(i));
        acc = (&acc * &num).div_exact(&den);
    }
    acc
}

/// Monotone GCD prefix `gcd_{0 <= i <= k} (n, C(n, i))`.
#[must_use]
pub fn gcd_prefix(n: u32, k: u32) -> u32 {
    let mut g = n;
    for i in 1..=k {
        let c = binomial_big(n, i).rem_u32(n);
        g = gcd_u128(u128::from(g), u128::from(c)) as u32;
    }
    g
}

/// Results for Control 1: monotone binomial-GCD threshold vs. boundary rebounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonotoneReboundSummary {
    pub c95_10_mod_85: u32,
    pub gcd_prefix_85: [u32; 4],
    pub primes_2_to_256: usize,
    pub composites_2_to_256: usize,
    pub monotone_exact_all: bool,
    pub rebound_composites_at_2p: usize,
}

/// Run Control 1 (`N = 85` witness + complete `2 <= N <= 256` sweep).
#[must_use]
pub fn run_monotone_rebound() -> MonotoneReboundSummary {
    let c95_10_mod_85 = binomial_big(95, 10).rem_u32(85);
    let gcd_prefix_85 = [
        gcd_prefix(85, 4),
        gcd_prefix(85, 5),
        gcd_prefix(85, 10),
        gcd_prefix(85, 17),
    ];
    let mut primes = 0usize;
    let mut composites = 0usize;
    let mut monotone_exact_all = true;
    let mut rebound_composites_at_2p = 0usize;
    for n in 2u32..=256 {
        let r = isqrt_u128(u128::from(n)) as u32;
        let g = gcd_prefix(n, r);
        let prime = is_prime_u64(u64::from(n));
        if prime {
            primes += 1;
            if g != n {
                monotone_exact_all = false;
            }
        } else {
            composites += 1;
            if g == n {
                monotone_exact_all = false;
            }
            let p = min_fac(u128::from(n)) as u32;
            if binomial_big(n + 2 * p, 2 * p).rem_u32(n) == 1 {
                rebound_composites_at_2p += 1;
            }
        }
    }
    MonotoneReboundSummary {
        c95_10_mod_85,
        gcd_prefix_85,
        primes_2_to_256: primes,
        composites_2_to_256: composites,
        monotone_exact_all,
        rebound_composites_at_2p,
    }
}

/// Window coprimality indicator `U_n(x, k) = 1[gcd(n, (x+1)...(x+k)) = 1]`.
#[must_use]
pub fn unit_flag(n: u64, x: u64, k: u64) -> u8 {
    for i in 1..=k {
        if gcd_u128(u128::from(n), u128::from(x + i)) != 1 {
            return 0;
        }
    }
    1
}

/// Exact `F_2`-rank of a `d x d` binary matrix via Gaussian elimination.
#[must_use]
pub fn rank_f2(mut rows: Vec<Vec<u8>>) -> usize {
    let m = rows.len();
    if m == 0 {
        return 0;
    }
    let cols = rows[0].len();
    let mut r = 0usize;
    for c in 0..cols {
        if let Some(piv) = (r..m).find(|&i| rows[i][c] == 1) {
            rows.swap(r, piv);
            let pivot_row = rows[r].clone();
            for (i, row) in rows.iter_mut().enumerate() {
                if i != r && row[c] == 1 {
                    for (cell, &pcell) in row[c..cols].iter_mut().zip(&pivot_row[c..cols]) {
                        *cell ^= pcell;
                    }
                }
            }
            r += 1;
            if r == m {
                break;
            }
        }
    }
    r
}

/// Results for Control 2: linear cache rank barrier vs. `O(1)` sliding counter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShiftCounterSummary {
    pub rank_77_k3: usize,
    pub bad_count_77_3_3: u64,
    pub bad_count_77_4_3: u64,
    pub matrices_tested: usize,
    pub all_full_rank: bool,
    pub counter_cells_checked: usize,
    pub counter_mismatches: usize,
}

/// Run Control 2 (`N = 77, k = 3` witness + sweep `5 <= N <= 200`).
#[must_use]
pub fn run_shift_counter() -> ShiftCounterSummary {
    let build_shift_matrix = |n: u64, k: u64| -> Vec<Vec<u8>> {
        let p = min_fac(u128::from(n)) as u64;
        let x0 = p - 2 * k - 1;
        let d = (k + 1) as usize;
        (0..d)
            .map(|i| {
                (0..d)
                    .map(|j| unit_flag(n, x0 + i as u64 + (k - j as u64), k))
                    .collect()
            })
            .collect()
    };

    let rank_77_k3 = rank_f2(build_shift_matrix(77, 3));
    let bad_flag =
        |n: u64, z: u64| -> u64 { u64::from(gcd_u128(u128::from(n), u128::from(z)) != 1) };
    let bad_count_direct =
        |n: u64, x: u64, k: u64| -> u64 { (1..=k).map(|i| bad_flag(n, x + i)).sum() };
    let bad_count_77_3_3 = bad_count_direct(77, 3, 3);
    let bad_count_77_4_3 = bad_count_direct(77, 4, 3);

    let mut matrices_tested = 0usize;
    let mut all_full_rank = true;
    let mut counter_cells_checked = 0usize;
    let mut counter_mismatches = 0usize;

    for n in 5u64..=200 {
        let p = min_fac(u128::from(n)) as u64;
        if p < 5 {
            continue;
        }
        let max_k = ((p - 1) / 2).min(12);
        for k in 1..=max_k {
            if 2 * k >= p {
                continue;
            }
            matrices_tested += 1;
            let rk = rank_f2(build_shift_matrix(n, k));
            if rk != (k + 1) as usize {
                all_full_rank = false;
            }
            // Slide the O(1) counter across x = 0..=100 and compare with unit_flag.
            let mut c = bad_count_direct(n, 0, k);
            for x in 0..=100u64 {
                counter_cells_checked += 1;
                let pred = u8::from(c == 0);
                if pred != unit_flag(n, x, k) {
                    counter_mismatches += 1;
                }
                c = c + bad_flag(n, x + k + 1) - bad_flag(n, x + 1);
            }
        }
    }

    ShiftCounterSummary {
        rank_77_k3,
        bad_count_77_3_3,
        bad_count_77_4_3,
        matrices_tested,
        all_full_rank,
        counter_cells_checked,
        counter_mismatches,
    }
}

/// Kempner threshold `d(m) = min { d >= 1 : m ∣ d! }`.
#[must_use]
pub fn kempner_threshold(m: u64) -> u64 {
    let mut rem = u128::from(m);
    let mut d = 1u64;
    loop {
        let g = gcd_u128(rem, u128::from(d));
        rem /= g;
        if rem == 1 {
            return d;
        }
        d += 1;
    }
}

/// Cyclic binary words of length `r >= 3` avoiding isolated `1`s (`010`) by brute force.
#[must_use]
pub fn cycle_edge_union_bruteforce(r: u32) -> u64 {
    let mut count = 0u64;
    let total = 1u32 << r;
    for mask in 0..total {
        let mut ok = true;
        for v in 0..r {
            if (mask >> v) & 1 == 1 {
                let prev = (v + r - 1) % r;
                let next = (v + 1) % r;
                if ((mask >> prev) & 1 == 0) && ((mask >> next) & 1 == 0) {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            count += 1;
        }
    }
    count
}

/// Cycle edge-union recurrence `U_3 = 5, U_4 = 10, U_5 = 17, U_n = 2 U_{n-1} - U_{n-2} + U_{n-3}`.
#[must_use]
pub fn cycle_edge_union_recurrence(r: usize) -> u128 {
    if r < 3 {
        return 0;
    }
    let (mut a, mut b, mut c) = (5u128, 10u128, 17u128);
    if r == 3 {
        return a;
    }
    if r == 4 {
        return b;
    }
    for _ in 5..r {
        let next = 2 * c + a - b;
        a = b;
        b = c;
        c = next;
    }
    c
}

/// Results for Control 3: Kempner Newton closure and cycle edge-union counts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewtonCycleSummary {
    pub kempner_256: u64,
    pub kempner_65536: u64,
    pub kempner_19683: u64,
    pub brute_matches_recurrence_3_to_20: bool,
    pub u_small: [u128; 4],
    pub u_20: u128,
    pub u_79: u128,
    pub all_exceed_half_pow_3_to_79: bool,
}

/// Run Control 3 (Kempner thresholds + brute-force cycle edge-unions `r = 3..20` + `U_79`).
#[must_use]
pub fn run_newton_and_cycles() -> NewtonCycleSummary {
    let mut brute_matches = true;
    for r in 3..=20u32 {
        if u128::from(cycle_edge_union_bruteforce(r)) != cycle_edge_union_recurrence(r as usize) {
            brute_matches = false;
        }
    }
    let all_exceed = (3..=79usize).all(|r| cycle_edge_union_recurrence(r) >= (1u128 << (r / 2)));
    NewtonCycleSummary {
        kempner_256: kempner_threshold(256),
        kempner_65536: kempner_threshold(65536),
        kempner_19683: kempner_threshold(19683),
        brute_matches_recurrence_3_to_20: brute_matches,
        u_small: [
            cycle_edge_union_recurrence(3),
            cycle_edge_union_recurrence(4),
            cycle_edge_union_recurrence(5),
            cycle_edge_union_recurrence(6),
        ],
        u_20: cycle_edge_union_recurrence(20),
        u_79: cycle_edge_union_recurrence(79),
        all_exceed_half_pow_3_to_79: all_exceed,
    }
}

/// Single corridor cell `trialCell(n, a, j)`.
#[must_use]
pub fn trial_cell(n: u128, a: u128, j: u128) -> u128 {
    let four_an = 4 * a * n;
    let t = isqrt_u128(four_an) + j;
    let t2 = t * t;
    if t2 < four_an {
        return 1;
    }
    let d = isqrt_u128(t2 - four_an);
    if d * d + four_an == t2 {
        gcd_u128(n, t + d)
    } else {
        1
    }
}

/// Close-square corridor scan over `1 <= a <= b`, `0 <= j <= b` (`b*(b+1)` cells).
#[must_use]
pub fn fast_corridor(n: u128, b: u128) -> u128 {
    for a in 1..=b {
        for j in 0..=b {
            let g = trial_cell(n, a, j);
            if 1 < g && g < n && n.is_multiple_of(g) {
                return g;
            }
        }
    }
    1
}

/// Results for Control 4: close-square corridor hits, misses, and semiprime sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorridorSummary {
    pub cell_1891_2_1: u128,
    pub fast_1891_11: u128,
    pub fast_114189877_27: u128,
    pub cells_114189877_27: u128,
    pub sweep_semiprimes: usize,
    pub sweep_corridor_hits: usize,
    pub sweep_corridor_misses: usize,
    pub sweep_hybrid_all_exact: bool,
}

/// Run Control 4 (`N = 1,891`, `N = 114,189,877`, and semiprime sweep `101 <= p < q <= 251`).
#[must_use]
pub fn run_corridor_controls() -> CorridorSummary {
    let primes: Vec<u64> = (101..=251).filter(|&x| is_prime_u64(x)).collect();
    let mut sweep_semiprimes = 0usize;
    let mut sweep_corridor_hits = 0usize;
    let mut sweep_corridor_misses = 0usize;
    let mut sweep_hybrid_all_exact = true;
    for i in 0..primes.len() {
        for j in (i + 1)..primes.len() {
            let p = u128::from(primes[i]);
            let q = u128::from(primes[j]);
            let n = p * q;
            let b = u128::from(128 - n.leading_zeros());
            sweep_semiprimes += 1;
            let g = fast_corridor(n, b);
            if g > 1 {
                sweep_corridor_hits += 1;
                if g != p && g != q {
                    sweep_hybrid_all_exact = false;
                }
            } else {
                sweep_corridor_misses += 1;
                if min_fac(n) != p {
                    sweep_hybrid_all_exact = false;
                }
            }
        }
    }
    CorridorSummary {
        cell_1891_2_1: trial_cell(1891, 2, 1),
        fast_1891_11: fast_corridor(1891, 11),
        fast_114189877_27: fast_corridor(114_189_877, 27),
        cells_114189877_27: 27 * 28,
        sweep_semiprimes,
        sweep_corridor_hits,
        sweep_corridor_misses,
        sweep_hybrid_all_exact,
    }
}

/// Results for Control 5: Steinfeld–Zheng lost-bit separation and parity-shifted recovery.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LostBitSummary {
    pub sz_183641_global: Vec<u64>,
    pub unshifted_183641_global: Vec<u64>,
    pub unshifted_183641_r1: Vec<u64>,
    pub parity_shifted_183641_r1: Vec<u64>,
    pub sz_2993_global: Vec<u64>,
    pub unshifted_2993_global: Vec<u64>,
    pub sweep_pairs: usize,
    pub sweep_sz_global_total: usize,
    pub sweep_unshifted_global_total: usize,
    pub sweep_sz_fixed_root_total: usize,
    pub sweep_unshifted_fixed_root_total: usize,
    pub sweep_parity_shifted_exact: bool,
}

/// Run Control 5 (`N = 183,641`, `N = 2,993`, and balanced semiprime sweep with `p ≡ q (mod 8)`).
#[must_use]
pub fn run_lost_bit_controls() -> LostBitSummary {
    let sz_classes_mod32 = |n: u64| -> Vec<u64> {
        let mut classes = Vec::new();
        for r in [1u64, 3, 5, 7] {
            if (r * r) % 8 == n % 8 {
                let r_inv = mod_inv(i128::from(r), 64).expect("odd unit mod 64") as u64;
                let a = ((r + r_inv * (n % 64)) / 2) % 32;
                if !classes.contains(&a) {
                    classes.push(a);
                }
            }
        }
        classes.sort_unstable();
        classes
    };

    let c183641 = sz_classes_mod32(183_641);
    let sz_183641_global: Vec<u64> = (429..=454)
        .filter(|t| c183641.contains(&(t % 32)))
        .collect();
    let unshifted_183641_global: Vec<u64> = (429..=454)
        .filter(|&t| (t * t) % 16 == 183_641 % 16)
        .collect();
    let unshifted_183641_r1: Vec<u64> = (429..=454)
        .filter(|&t| (t * t) % 16 == 183_641 % 16 && t % 4 == 1)
        .collect();
    let parity_shifted_183641_r1: Vec<u64> = (429..=454)
        .filter(|&t| (t * t) % 128 == (183_641 + 16) % 128 && t % 4 == 1)
        .collect();

    let c2993 = sz_classes_mod32(2993);
    let sz_2993_global: Vec<u64> = (55..=58).filter(|t| c2993.contains(&(t % 32))).collect();
    let unshifted_2993_global: Vec<u64> =
        (55..=58).filter(|&t| (t * t) % 16 == 2993 % 16).collect();

    let primes: Vec<u64> = (101..500).filter(|&x| is_prime_u64(x)).collect();
    let mut sweep_pairs = 0usize;
    let mut sweep_sz_global_total = 0usize;
    let mut sweep_unshifted_global_total = 0usize;
    let mut sweep_sz_fixed_root_total = 0usize;
    let mut sweep_unshifted_fixed_root_total = 0usize;
    let mut sweep_parity_shifted_exact = true;

    for i in 0..primes.len() {
        for j in (i + 1)..primes.len() {
            let p = primes[i];
            let q = primes[j];
            if p % 8 != q % 8 || 4 * q >= 5 * p {
                continue;
            }
            let n = p * q;
            let lo = ceil_isqrt_u128(u128::from(n)) as u64;
            let hi = (isqrt_u128(9 * u128::from(n) / 8)) as u64;
            let t_true = (p + q) / 2;
            let classes = sz_classes_mod32(n);
            let r = p % 8;
            let r_inv = mod_inv(i128::from(r), 64).expect("odd unit") as u64;
            let a_r = ((r + r_inv * (n % 64)) / 2) % 32;
            let sign_r = r % 4;

            sweep_pairs += 1;
            sweep_sz_global_total += (lo..=hi).filter(|t| classes.contains(&(t % 32))).count();
            sweep_unshifted_global_total += (lo..=hi).filter(|&t| (t * t) % 16 == n % 16).count();
            sweep_sz_fixed_root_total += (lo..=hi).filter(|&t| t % 32 == a_r).count();
            sweep_unshifted_fixed_root_total += (lo..=hi)
                .filter(|&t| (t * t) % 16 == n % 16 && t % 4 == sign_r)
                .count();

            // Verify parity-shifted congruence whenever k - h = (q - p)/8 is odd.
            if ((q - p) / 8) % 2 == 1
                && ((t_true * t_true) % 128 != (n + 16) % 128 || t_true % 4 != sign_r)
            {
                sweep_parity_shifted_exact = false;
            }
        }
    }

    LostBitSummary {
        sz_183641_global,
        unshifted_183641_global,
        unshifted_183641_r1,
        parity_shifted_183641_r1,
        sz_2993_global,
        unshifted_2993_global,
        sweep_pairs,
        sweep_sz_global_total,
        sweep_unshifted_global_total,
        sweep_sz_fixed_root_total,
        sweep_unshifted_fixed_root_total,
        sweep_parity_shifted_exact,
    }
}

/// Multiplication in `(Z/nZ)[u]/(u^2 - d)`.
#[must_use]
pub fn quad_mul(d: i128, n: u128, x: (u128, u128), y: (u128, u128)) -> (u128, u128) {
    let d_mod = d.rem_euclid(n as i128) as u128;
    let re = (mul_mod(x.0, y.0, n) + mul_mod(d_mod, mul_mod(x.1, y.1, n), n)) % n;
    let im = (mul_mod(x.0, y.1, n) + mul_mod(x.1, y.0, n)) % n;
    (re, im)
}

/// Binary powering in `(Z/nZ)[u]/(u^2 - d)`.
#[must_use]
pub fn quad_pow(d: i128, n: u128, mut base: (u128, u128), mut exp: u128) -> (u128, u128) {
    let mut acc = (1 % n, 0);
    while exp > 0 {
        if exp & 1 == 1 {
            acc = quad_mul(d, n, acc, base);
        }
        base = quad_mul(d, n, base, base);
        exp >>= 1;
    }
    acc
}

/// Construct `z = (5 + u) / (5 - u) = ((25 + d)/(25 - d), 10/(25 - d))` in `(Z/nZ)[u]/(u^2 - d)`.
#[must_use]
pub fn quad_seed(d: i128, n: u128) -> Option<(u128, u128)> {
    let inv = mod_inv(25 - d, n as i128)?;
    let num_re = (25 + d).rem_euclid(n as i128) as u128;
    Some((mul_mod(num_re, inv, n), mul_mod(10, inv, n)))
}

/// Carry-ordered lifted dual-phase band factorizer (two-table CRT screen with lifted local moduli).
/// Returns `(factor, visits, tests)` for balanced odd semiprime `n`.
#[must_use]
pub fn dual_phase_band_factor(n: u128) -> (u128, u64, u64) {
    let small_primes: [u64; 14] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43];
    for p in small_primes {
        if n.is_multiple_of(u128::from(p)) {
            return (u128::from(p), 0, 1);
        }
    }
    let s = isqrt_u128(n);
    if s * s == n {
        return (s, 0, 1);
    }

    let h = ceil_isqrt_u128(n);
    let c_exp = n / 2 + 1 - h;
    let w0 = isqrt_u128(9 * n / 8) - h + 1;
    let d_loc: u128 = (if n % 4 == 3 { 4 } else { 2 }) * (if n % 3 == 2 { 3 } else { 1 });
    let j0 = c_exp % d_loc;
    let w = if w0 > j0 {
        (w0 - 1 - j0) / d_loc + 1
    } else {
        1
    };

    // Build lifted local residue screens.
    let mut bases: Vec<u64> = Vec::new();
    let mut masks: Vec<u64> = Vec::new();
    let mut prod = 1u128;
    if n % 4 == 1 {
        let m: u64 = if n % 8 == 5 { 8 } else { 16 };
        let mut mask = 0u64;
        for i in 0..m {
            let v = h + j0 + d_loc * u128::from(i);
            let r = (v * v - n) % u128::from(4 * m);
            if (m == 8 && r == 4) || (m == 16 && (r == 0 || r == 16)) {
                mask |= 1u64 << i;
            }
        }
        bases.push(m);
        masks.push(mask);
        prod *= u128::from(m);
    }
    if n % 3 == 1 {
        let mut mask = 0u64;
        for i in 0..9u64 {
            let t = (h + j0 + d_loc * u128::from(i)) % 9;
            if (t * t) % 9 == n % 9 {
                mask |= 1u64 << i;
            }
        }
        bases.push(9);
        masks.push(mask);
        prod *= 9;
    }
    for &p in &small_primes {
        if d_loc.is_multiple_of(u128::from(p)) || p == 3 {
            continue;
        }
        if prod >= w {
            break;
        }
        let mut sq = 0u64;
        for v in 0..=(p / 2) {
            sq |= 1u64 << ((v * v) % p);
        }
        let nh = (n % u128::from(p)) as u64;
        let mut mask = 0u64;
        for i in 0..p {
            let v = ((h + j0 + d_loc * u128::from(i)) % u128::from(p)) as u64;
            let rem = (v * v + p - nh) % p;
            if ((sq >> rem) & 1) == 1 {
                mask |= 1u64 << i;
            }
        }
        bases.push(p);
        masks.push(mask);
        prod *= u128::from(p);
    }

    // Partition bases into two CRT tables (A, B) with balanced cardinalities.
    let mut split_mask = 0u32;
    let mut best_cost = u128::MAX;
    let k_bases = bases.len();
    let total_cards: u128 = masks.iter().map(|m| u128::from(m.count_ones())).product();
    for subset in 0..(1u32 << k_bases) {
        let mut sz_a = 1u128;
        for (i, &m) in masks.iter().enumerate() {
            if (subset >> i) & 1 == 1 {
                sz_a *= u128::from(m.count_ones());
            }
        }
        let sz_b = total_cards / sz_a;
        let bands = w.div_ceil(prod) + 1;
        let cost = 14 * sz_a + 7 * sz_b + 7 * bands * sz_b;
        if cost < best_cost {
            best_cost = cost;
            split_mask = subset;
        }
    }

    let mut bases_a = Vec::new();
    let mut masks_a = Vec::new();
    let mut bases_b = Vec::new();
    let mut masks_b = Vec::new();
    let mut mod_a = 1u128;
    let mut mod_b = 1u128;
    for i in 0..k_bases {
        if (split_mask >> i) & 1 == 1 {
            bases_a.push(bases[i]);
            masks_a.push(masks[i]);
            mod_a *= u128::from(bases[i]);
        } else {
            bases_b.push(bases[i]);
            masks_b.push(masks[i]);
            mod_b *= u128::from(bases[i]);
        }
    }

    // Enumerate CRT-admissible offsets for side A (multiples of mod_b) and side B (multiples of mod_a).
    let enum_side = |bs: &[u64], ms: &[u64], stride: u128| -> Vec<u128> {
        let mut cur = vec![0u128];
        let mut cur_mod = 1u128;
        for (&p, &mask) in bs.iter().zip(ms.iter()) {
            let p128 = u128::from(p);
            let stride_inv = mod_inv((stride % p128) as i128, p128 as i128).expect("coprime CRT");
            let mut next = Vec::new();
            for &x in &cur {
                for r in 0..p {
                    if ((mask >> r) & 1) == 0 {
                        continue;
                    }
                    // Solve (x + cur_mod * q) * stride ≡ r (mod p)
                    let target = (u128::from(r) * stride_inv) % p128;
                    let diff = (target + p128 - (x % p128)) % p128;
                    let cm_inv =
                        mod_inv((cur_mod % p128) as i128, p128 as i128).expect("coprime CRT");
                    let q = (diff * cm_inv) % p128;
                    next.push(x + cur_mod * q);
                }
            }
            cur = next;
            cur_mod *= p128;
        }
        cur
    };

    let offs_a = enum_side(&bases_a, &masks_a, mod_b);
    let offs_b = enum_side(&bases_b, &masks_b, mod_a);

    let inv2 = n.div_ceil(2);
    let step_a = pow_mod(2, d_loc * mod_b, n);
    let step_b = pow_mod(inv2, d_loc * mod_a, n);
    let mut table_a: HashMap<u128, Vec<u128>> = HashMap::with_capacity(offs_a.len());
    for t in offs_a {
        let key = pow_mod(step_a, t, n);
        table_a.entry(key).or_default().push(t * mod_b);
    }

    let base_b = pow_mod(2, c_exp - j0 + d_loc * prod, n);
    let mut keys_b: Vec<(u128, u128)> = offs_b
        .into_iter()
        .map(|y| {
            let key = mul_mod(base_b, pow_mod(step_b, y, n), n);
            (key, y * mod_a)
        })
        .collect();
    let band_step = pow_mod(inv2, d_loc * prod, n);
    let bands = w.div_ceil(prod) + 1;
    let mut visits = 0u64;
    let mut tests = 0u64;

    for k in 0..bands {
        for (key, y_step) in &mut keys_b {
            visits += 1;
            if let Some(steps) = table_a.get(key) {
                for &x_step in steps {
                    let z = x_step + *y_step + k * prod;
                    if z < prod || z - prod >= w {
                        continue;
                    }
                    tests += 1;
                    let j = j0 + d_loc * (z - prod);
                    let t = h + j;
                    let rem = t * t - n;
                    let y0 = isqrt_u128(rem);
                    if y0 * y0 == rem && t > y0 + 1 {
                        return (t - y0, visits, tests);
                    }
                }
            }
            if k + 1 < bands {
                *key = mul_mod(*key, band_step, n);
            }
        }
    }
    (1, visits, tests)
}

/// Results for Control 6: dual phase filters, 4-vs.-2 trace peaks, Haar tower, and band factorizer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualPhaseSummary {
    pub clock_1891_powers: [u128; 3],
    pub quad_1891_z945: (u128, u128),
    pub trace2_1891: u128,
    pub peaks_3569: Vec<u128>,
    pub unique_full_hit_3569: u128,
    pub sweep_semiprimes: usize,
    pub sweep_four_peak_count: usize,
    pub sweep_two_peak_count: usize,
    pub sweep_criterion_exact: bool,
    pub haar_pythagoras_exact: bool,
    pub band_factors: Vec<(u128, u128)>,
}

/// Run Control 6 (`N = 1,891`, `N = 3,569`, semiprime peak sweep, Haar tower, band factorizer).
#[must_use]
pub fn run_dual_phase_controls() -> DualPhaseSummary {
    let clock_1891_powers = [
        pow_mod(2, 902, 1891),
        pow_mod(3, 902, 1891),
        pow_mod(5, 902, 1891),
    ];
    let z1891 = quad_seed(-1, 1891).expect("seed mod 1891");
    let quad_1891_z945 = quad_pow(-1, 1891, z1891, 945);
    let trace2_1891 = (2 * quad_1891_z945.0) % 1891;

    let z3569 = quad_seed(3, 3569).expect("seed mod 3569");
    let target3569 = quad_pow(3, 3569, z3569, 1784);
    let mut peaks_3569 = Vec::new();
    let mut unique_full_hit_3569 = 0u128;
    let mut cur = (1u128, 0u128);
    for e in 0..1804u128 {
        if cur.0 == target3569.0 {
            peaks_3569.push(e);
        }
        if cur == target3569 {
            unique_full_hit_3569 = e;
        }
        cur = quad_mul(3, 3569, cur, z3569);
    }

    // Semiprime sweep checking `peaks == 4 ↔ g ∣ 2` (for `d` with `(d/p) = -1, (d/q) = +1`).
    let primes: Vec<u64> = (29..=131).filter(|&x| is_prime_u64(x)).collect();
    let mut sweep_semiprimes = 0usize;
    let mut sweep_four_peak_count = 0usize;
    let mut sweep_two_peak_count = 0usize;
    let mut sweep_criterion_exact = true;

    for i in 0..primes.len() {
        for j in (i + 1)..primes.len() {
            let p = primes[i];
            let q = primes[j];
            let n = u128::from(p) * u128::from(q);
            let mut chosen: Option<(i128, (u128, u128))> = None;
            for d in [
                -1i128, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -10, 11, -11, 13, -13,
            ] {
                if jacobi(d, i128::from(p)) == -1
                    && jacobi(d, i128::from(q)) == 1
                    && let Some(z) = quad_seed(d, n)
                {
                    chosen = Some((d, z));
                    break;
                }
            }
            let Some((d, z)) = chosen else { continue };
            let ord_in = |modp: u128, bound: u128| -> u128 {
                let zp = (z.0 % modp, z.1 % modp);
                let mut best = bound;
                let mut k = 1u128;
                while k * k <= bound {
                    if bound.is_multiple_of(k) {
                        if quad_pow(d, modp, zp, k) == (1, 0) && k < best {
                            best = k;
                        }
                        let qk = bound / k;
                        if quad_pow(d, modp, zp, qk) == (1, 0) && qk < best {
                            best = qk;
                        }
                    }
                    k += 1;
                }
                best
            };
            let a = ord_in(u128::from(p), u128::from(p + 1));
            let b = ord_in(u128::from(q), u128::from(q - 1));
            let g = gcd_u128(a, b);
            let lcm = a / g * b;
            let v = u128::from((q - p) / 2);
            // Skip degenerate cases where 2v is a multiple of a or b.
            if (2 * v).is_multiple_of(a) || (2 * v).is_multiple_of(b) {
                continue;
            }
            let target = quad_pow(d, n, z, (n - 1) / 2);
            let mut count = 0usize;
            let mut pt = (1u128, 0u128);
            for _ in 0..lcm {
                if pt.0 == target.0 {
                    count += 1;
                }
                pt = quad_mul(d, n, pt, z);
            }
            sweep_semiprimes += 1;
            let expected = if (2 * v).is_multiple_of(g) { 4 } else { 2 };
            if expected == 4 {
                sweep_four_peak_count += 1;
            } else {
                sweep_two_peak_count += 1;
            }
            if count != expected {
                sweep_criterion_exact = false;
            }
        }
    }

    // Haar-orthogonal density tower check for m in {2, 4, 8, 16, 32, 64}.
    let mut haar_pythagoras_exact = true;
    for &n in &[1891i128, 3569i128] {
        for &m in &[2i128, 4, 8, 16, 32, 64] {
            let weights: Vec<i128> = (0..m)
                .map(|r| {
                    (0..m)
                        .filter(|&x| ((x * x - n).rem_euclid(m)) == r.rem_euclid(m))
                        .count() as i128
                })
                .collect();
            let sum_w: i128 = weights.iter().sum();
            let lhs_detail: i128 = weights.iter().map(|&w| (m * w - sum_w).pow(2)).sum();
            let lhs = lhs_detail + m * sum_w * sum_w;
            let rhs: i128 = m * m * weights.iter().map(|&w| w * w).sum::<i128>();
            if lhs != rhs {
                haar_pythagoras_exact = false;
            }
        }
    }

    // Carry-ordered lifted dual-phase band factorizer on benchmark balanced semiprimes
    // (including 114,189,877 which the close-square corridor missed!).
    let targets: [(u128, u128); 5] = [
        (31, 61),         // 1,891
        (43, 83),         // 3,569
        (409, 449),       // 183,641
        (10_007, 11_411), // 114,189,877 (corridor miss!)
        (65_537, 73_939), // 4,845,740,243 (33-bit)
    ];
    let mut band_factors = Vec::new();
    for (p, q) in targets {
        let n = p * q;
        let (f, _, _) = dual_phase_band_factor(n);
        assert!(f == p || f == q, "dual-phase band factorizer failed on {n}");
        band_factors.push((n, f.min(n / f)));
    }

    DualPhaseSummary {
        clock_1891_powers,
        quad_1891_z945,
        trace2_1891,
        peaks_3569,
        unique_full_hit_3569,
        sweep_semiprimes,
        sweep_four_peak_count,
        sweep_two_peak_count,
        sweep_criterion_exact,
        haar_pythagoras_exact,
        band_factors,
    }
}

/// Exact affine point addition on Montgomery curve `B*y^2 = x^3 + A*x^2 + x` over `Q`.
#[must_use]
pub fn mont_add(
    p: Option<&(BigRat, BigRat)>,
    t: Option<&(BigRat, BigRat)>,
    a: i64,
    b: i64,
) -> Option<(BigRat, BigRat)> {
    let Some((x, y)) = p else {
        return t.cloned();
    };
    let Some((z, w)) = t else {
        return p.cloned();
    };
    let neg_w = BigRat::new(-&w.num, w.den.clone());
    if x == z && y == &neg_w {
        return None;
    }
    let a_r = BigRat::from_i64(a);
    let b_r = BigRat::from_i64(b);
    let s = if x != z {
        y.sub_ref(w).div_ref(&x.sub_ref(z))
    } else {
        let x2 = x.mul_ref(x);
        let num = BigRat::from_i64(3)
            .mul_ref(&x2)
            .add_ref(&BigRat::from_i64(2 * a).mul_ref(x))
            .add_ref(&BigRat::from_i64(1));
        let den = BigRat::from_i64(2 * b).mul_ref(y);
        num.div_ref(&den)
    };
    let u = b_r
        .mul_ref(&s.mul_ref(&s))
        .sub_ref(&a_r)
        .sub_ref(x)
        .sub_ref(z);
    let v = s.mul_ref(&x.sub_ref(&u)).sub_ref(y);
    Some((u, v))
}

/// Results for Control 7: Montgomery content (24 curves / 2,880 pairs + W8) and schedule controls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MontgomeryScheduleSummary {
    pub curves_tested: usize,
    pub pairs_tested: usize,
    pub all_content_exact: bool,
    pub all_rescale_exact: bool,
    pub witness_v11_5p_plus_2p: u32,
    pub witness_v11_6p_plus_p: u32,
    pub witness_same_projective_point: bool,
    pub horizon_invariance_exact: bool,
    pub quotient_fiber_exact: bool,
}

/// Run Control 7 (exact `content.py` 24-curve / 2,880-pair test + W8 + T4b schedule controls).
#[must_use]
pub fn run_montgomery_and_schedule() -> MontgomeryScheduleSummary {
    let a_vals = [0i64, 1, 3, 4, 5, 7, 8, 9];
    let t_vals = [2i64, 3, 5];
    let mut curves_tested = 0usize;
    let mut pairs_tested = 0usize;
    let mut all_content_exact = true;
    let mut all_rescale_exact = true;
    let mut witness_v11_5p_plus_2p = 0u32;
    let mut witness_v11_6p_plus_p = 0u32;
    let mut witness_same_projective_point = false;

    for &a in &a_vals {
        for &t in &t_vals {
            curves_tested += 1;
            let b = t * t * t + a * t * t + t;
            let bad = BigInt::from_i64((2 * b * (a * a - 4)).abs());
            let p_pt = (BigRat::from_i64(t), BigRat::from_i64(1));
            let mut pts: Vec<Option<(BigRat, BigRat)>> = Vec::with_capacity(33);
            pts.push(None);
            for _ in 0..32 {
                let next = mont_add(pts.last().expect("nonempty").as_ref(), Some(&p_pt), a, b);
                pts.push(next);
            }
            let coords = |idx: usize| -> (&BigInt, &BigInt) {
                let (x, _) = pts[idx].as_ref().expect("nonzero point");
                (&x.num, &x.den)
            };

            for i in 2..17usize {
                for j in 1..i {
                    pairs_tested += 1;
                    let (x, z) = coords(i);
                    let (y, w) = coords(j);
                    let (d, e) = coords(i - j);
                    let (u, v) = coords(i + j);
                    let xy_zw = &(x * y) - &(z * w);
                    let xw_zy = &(x * w) - &(z * y);
                    let cap_x = e * &(&xy_zw * &xy_zw);
                    let cap_z = d * &(&xw_zy * &xw_zy);
                    if &cap_x * v != &cap_z * u {
                        all_content_exact = false;
                    }
                    let g = cap_x.gcd(&cap_z);
                    let de = d * e;
                    if g.strip_bad(&bad) != de.strip_bad(&bad) {
                        all_content_exact = false;
                    }
                    // Rescaling weight check `(f*g)^2 * h`.
                    let f = BigInt::from_u64((2 + i) as u64);
                    let gs = BigInt::from_u64((3 + j) as u64);
                    let hs = BigInt::from_u64((i + j + 1) as u64);
                    let fg = &f * &gs;
                    let scale = &(&fg * &fg) * &hs;
                    let x2 = &scale * &cap_x;
                    let z2 = &scale * &cap_z;
                    if x2.gcd(&z2) != &scale * &g {
                        all_rescale_exact = false;
                    }
                    if a == 0 && t == 2 && i == 5 && j == 2 {
                        witness_v11_5p_plus_2p = g.valuation_u32(11);
                    }
                    if a == 0 && t == 2 && i == 6 && j == 1 {
                        witness_v11_6p_plus_p = g.valuation_u32(11);
                        let (x5, z5) = coords(5);
                        let (x2p, z2p) = coords(2);
                        let (d3, e3) = coords(3);
                        let f1 = &(x5 * x2p) - &(z5 * z2p);
                        let h1 = &(x5 * z2p) - &(z5 * x2p);
                        let r1x = e3 * &(&f1 * &f1);
                        let r1z = d3 * &(&h1 * &h1);
                        witness_same_projective_point = &r1x * &cap_z == &r1z * &cap_x;
                    }
                }
            }
        }
    }

    // T4b horizon-permutation invariance and quotient-fiber periodicity checks.
    let mut horizon_invariance_exact = true;
    for target in 0usize..24 {
        let base: Vec<usize> = (0..24).collect();
        let pre = &base[..6];
        let win = &base[6..18];
        let tail = &base[18..];
        let mut perm: Vec<usize> = win.iter().copied().filter(|x| x % 3 == 0).collect();
        perm.extend(win.iter().copied().filter(|x| x % 3 != 0));
        let mut s1 = Vec::new();
        s1.extend_from_slice(pre);
        s1.extend_from_slice(win);
        s1.extend_from_slice(tail);
        let mut s2 = Vec::new();
        s2.extend_from_slice(pre);
        s2.extend_from_slice(&perm);
        s2.extend_from_slice(tail);
        let in_h1 = s1[..18].contains(&target);
        let in_h2 = s2[..18].contains(&target);
        if in_h1 != in_h2 {
            horizon_invariance_exact = false;
        }
        if !in_h1 {
            let r1 = s1.iter().position(|&x| x == target);
            let r2 = s2.iter().position(|&x| x == target);
            if r1 != r2 {
                horizon_invariance_exact = false;
            }
        }
    }

    let mut quotient_fiber_exact = true;
    for m in [5u64, 7, 11, 13] {
        for k in [2u64, 3, 6] {
            let d = 2 * k;
            for n in 0..50u64 {
                for t in 1..=4u64 {
                    let n2 = n + m * d * t;
                    if (k * n2) % m != (k * n) % m || (n2 / k) % m != (n / k) % m || n2 % k != n % k
                    {
                        quotient_fiber_exact = false;
                    }
                }
            }
        }
    }

    MontgomeryScheduleSummary {
        curves_tested,
        pairs_tested,
        all_content_exact,
        all_rescale_exact,
        witness_v11_5p_plus_2p,
        witness_v11_6p_plus_p,
        witness_same_projective_point,
        horizon_invariance_exact,
        quotient_fiber_exact,
    }
}

/// Format all seven control summaries as deterministic compact JSON.
#[must_use]
pub fn full_report_json() -> String {
    let c1 = run_monotone_rebound();
    let c2 = run_shift_counter();
    let c3 = run_newton_and_cycles();
    let c4 = run_corridor_controls();
    let c5 = run_lost_bit_controls();
    let c6 = run_dual_phase_controls();
    let c7 = run_montgomery_and_schedule();

    let fmt_u64_vec = |v: &[u64]| -> String {
        let items: Vec<String> = v.iter().map(ToString::to_string).collect();
        format!("[{}]", items.join(","))
    };
    let fmt_u128_vec = |v: &[u128]| -> String {
        let items: Vec<String> = v.iter().map(ToString::to_string).collect();
        format!("[{}]", items.join(","))
    };
    let fmt_pairs = |v: &[(u128, u128)]| -> String {
        let items: Vec<String> = v.iter().map(|(a, b)| format!("[{a},{b}]")).collect();
        format!("[{}]", items.join(","))
    };

    format!(
        concat!(
            "{{\n",
            "  \"monotone_rebound\": {{\"c95_10_mod_85\": {}, \"gcd_prefix_85\": [{},{},{},{}], ",
            "\"primes_2_to_256\": {}, \"composites_2_to_256\": {}, \"monotone_exact_all\": {}, ",
            "\"rebound_composites_at_2p\": {}}},\n",
            "  \"shift_counter\": {{\"rank_77_k3\": {}, \"bad_count_77_3_3\": {}, \"bad_count_77_4_3\": {}, ",
            "\"matrices_tested\": {}, \"all_full_rank\": {}, \"counter_cells_checked\": {}, ",
            "\"counter_mismatches\": {}}},\n",
            "  \"newton_cycles\": {{\"kempner_256\": {}, \"kempner_65536\": {}, \"kempner_19683\": {}, ",
            "\"brute_matches_recurrence_3_to_20\": {}, \"u_small\": [{},{},{},{}], \"u_20\": {}, ",
            "\"u_79\": {}, \"all_exceed_half_pow_3_to_79\": {}}},\n",
            "  \"corridor\": {{\"cell_1891_2_1\": {}, \"fast_1891_11\": {}, \"fast_114189877_27\": {}, ",
            "\"cells_114189877_27\": {}, \"sweep_semiprimes\": {}, \"sweep_corridor_hits\": {}, ",
            "\"sweep_corridor_misses\": {}, \"sweep_hybrid_all_exact\": {}}},\n",
            "  \"lost_bit\": {{\"sz_183641_global\": {}, \"unshifted_183641_global\": {}, ",
            "\"unshifted_183641_r1\": {}, \"parity_shifted_183641_r1\": {}, ",
            "\"sz_2993_global\": {}, \"unshifted_2993_global\": {}, \"sweep_pairs\": {}, ",
            "\"sweep_sz_global_total\": {}, \"sweep_unshifted_global_total\": {}, ",
            "\"sweep_sz_fixed_root_total\": {}, \"sweep_unshifted_fixed_root_total\": {}, ",
            "\"sweep_parity_shifted_exact\": {}}},\n",
            "  \"dual_phase\": {{\"clock_1891_powers\": [{},{},{}], \"quad_1891_z945\": [{},{}], ",
            "\"trace2_1891\": {}, \"peaks_3569\": {}, \"unique_full_hit_3569\": {}, ",
            "\"sweep_semiprimes\": {}, \"sweep_four_peak_count\": {}, \"sweep_two_peak_count\": {}, ",
            "\"sweep_criterion_exact\": {}, \"haar_pythagoras_exact\": {}, \"band_factors\": {}}},\n",
            "  \"montgomery_schedule\": {{\"curves_tested\": {}, \"pairs_tested\": {}, ",
            "\"all_content_exact\": {}, \"all_rescale_exact\": {}, \"witness_v11_5p_plus_2p\": {}, ",
            "\"witness_v11_6p_plus_p\": {}, \"witness_same_projective_point\": {}, ",
            "\"horizon_invariance_exact\": {}, \"quotient_fiber_exact\": {}}}\n",
            "}}"
        ),
        c1.c95_10_mod_85,
        c1.gcd_prefix_85[0],
        c1.gcd_prefix_85[1],
        c1.gcd_prefix_85[2],
        c1.gcd_prefix_85[3],
        c1.primes_2_to_256,
        c1.composites_2_to_256,
        c1.monotone_exact_all,
        c1.rebound_composites_at_2p,
        c2.rank_77_k3,
        c2.bad_count_77_3_3,
        c2.bad_count_77_4_3,
        c2.matrices_tested,
        c2.all_full_rank,
        c2.counter_cells_checked,
        c2.counter_mismatches,
        c3.kempner_256,
        c3.kempner_65536,
        c3.kempner_19683,
        c3.brute_matches_recurrence_3_to_20,
        c3.u_small[0],
        c3.u_small[1],
        c3.u_small[2],
        c3.u_small[3],
        c3.u_20,
        c3.u_79,
        c3.all_exceed_half_pow_3_to_79,
        c4.cell_1891_2_1,
        c4.fast_1891_11,
        c4.fast_114189877_27,
        c4.cells_114189877_27,
        c4.sweep_semiprimes,
        c4.sweep_corridor_hits,
        c4.sweep_corridor_misses,
        c4.sweep_hybrid_all_exact,
        fmt_u64_vec(&c5.sz_183641_global),
        fmt_u64_vec(&c5.unshifted_183641_global),
        fmt_u64_vec(&c5.unshifted_183641_r1),
        fmt_u64_vec(&c5.parity_shifted_183641_r1),
        fmt_u64_vec(&c5.sz_2993_global),
        fmt_u64_vec(&c5.unshifted_2993_global),
        c5.sweep_pairs,
        c5.sweep_sz_global_total,
        c5.sweep_unshifted_global_total,
        c5.sweep_sz_fixed_root_total,
        c5.sweep_unshifted_fixed_root_total,
        c5.sweep_parity_shifted_exact,
        c6.clock_1891_powers[0],
        c6.clock_1891_powers[1],
        c6.clock_1891_powers[2],
        c6.quad_1891_z945.0,
        c6.quad_1891_z945.1,
        c6.trace2_1891,
        fmt_u128_vec(&c6.peaks_3569),
        c6.unique_full_hit_3569,
        c6.sweep_semiprimes,
        c6.sweep_four_peak_count,
        c6.sweep_two_peak_count,
        c6.sweep_criterion_exact,
        c6.haar_pythagoras_exact,
        fmt_pairs(&c6.band_factors),
        c7.curves_tested,
        c7.pairs_tested,
        c7.all_content_exact,
        c7.all_rescale_exact,
        c7.witness_v11_5p_plus_2p,
        c7.witness_v11_6p_plus_p,
        c7.witness_same_projective_point,
        c7.horizon_invariance_exact,
        c7.quotient_fiber_exact,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_monotone_rebound_and_w1() {
        let s = run_monotone_rebound();
        assert_eq!(s.c95_10_mod_85, 1);
        assert_eq!(s.gcd_prefix_85, [85, 17, 17, 1]);
        assert_eq!(s.primes_2_to_256, 54);
        assert_eq!(s.composites_2_to_256, 201);
        assert!(s.monotone_exact_all);
    }

    #[test]
    fn test_shift_rank_and_counter_w2() {
        let s = run_shift_counter();
        assert_eq!(s.rank_77_k3, 4);
        assert_eq!(s.bad_count_77_3_3, 0);
        assert_eq!(s.bad_count_77_4_3, 1);
        assert!(s.all_full_rank);
        assert_eq!(s.counter_mismatches, 0);
    }

    #[test]
    fn test_newton_kempner_and_cycle_unions_w3() {
        let s = run_newton_and_cycles();
        assert_eq!(s.kempner_256, 10);
        assert_eq!(s.kempner_65536, 18);
        assert_eq!(s.kempner_19683, 21);
        assert!(s.brute_matches_recurrence_3_to_20);
        assert_eq!(s.u_small, [5, 10, 17, 29]);
        assert_eq!(s.u_79, 19_746_989_890_722_951_446);
        assert!(s.all_exceed_half_pow_3_to_79);
    }

    #[test]
    fn test_corridor_controls_w4_w5() {
        let s = run_corridor_controls();
        assert_eq!(s.cell_1891_2_1, 31);
        assert_eq!(s.fast_1891_11, 61);
        assert_eq!(s.fast_114189877_27, 1);
        assert_eq!(s.cells_114189877_27, 756);
        assert!(s.sweep_hybrid_all_exact);
    }

    #[test]
    fn test_lost_bit_controls_w7() {
        let s = run_lost_bit_controls();
        assert_eq!(s.sz_183641_global, vec![429, 435, 443, 453]);
        assert_eq!(
            s.unshifted_183641_global,
            vec![429, 435, 437, 443, 445, 451, 453]
        );
        assert_eq!(s.unshifted_183641_r1, vec![429, 437, 445, 453]);
        assert_eq!(s.parity_shifted_183641_r1, vec![429]);
        assert_eq!(s.sz_2993_global, vec![57]);
        assert_eq!(s.unshifted_2993_global, vec![55, 57]);
        assert!(s.sweep_parity_shifted_exact);
    }

    #[test]
    fn test_dual_phase_and_band_factorizer_w5_w6() {
        let s = run_dual_phase_controls();
        assert_eq!(s.clock_1891_powers, [4, 9, 25]);
        assert_eq!(s.quad_1891_z945, (1220, 1831));
        assert_eq!(s.trace2_1891, 549);
        assert_eq!(s.peaks_3569, vec![20, 636, 1168, 1784]);
        assert_eq!(s.unique_full_hit_3569, 1784);
        assert!(s.sweep_criterion_exact);
        assert!(s.haar_pythagoras_exact);
        assert_eq!(s.band_factors.len(), 5);
    }

    #[test]
    fn test_montgomery_content_2880_and_schedule_w8() {
        let s = run_montgomery_and_schedule();
        assert_eq!(s.curves_tested, 24);
        assert_eq!(s.pairs_tested, 2880);
        assert!(s.all_content_exact);
        assert!(s.all_rescale_exact);
        assert_eq!(s.witness_v11_5p_plus_2p, 2);
        assert_eq!(s.witness_v11_6p_plus_p, 0);
        assert!(s.witness_same_projective_point);
        assert!(s.horizon_invariance_exact);
        assert!(s.quotient_fiber_exact);
    }
}
