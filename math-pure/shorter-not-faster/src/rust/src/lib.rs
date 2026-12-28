//! Independent zero-dependency Rust 2024 verification controls for
//! **Shorter Is Not Faster: Reproducible Benchmarks, Negative Controls,
//! and Audits of Integer Factorization in an Absolute Shtuka**.

pub mod bigint;

use crate::bigint::BigInt;
use std::collections::BTreeMap;

/// Exact greatest common divisor of two unsigned 64-bit integers.
#[must_use]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Modular inverse of `a` modulo `m` when `gcd(a, m) = 1`.
#[must_use]
pub fn mod_inv_u64(a: u64, m: u64) -> Option<u64> {
    let mut t = 0i128;
    let mut new_t = 1i128;
    let mut r = i128::from(m);
    let mut new_r = i128::from(a % m);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += i128::from(m);
    }
    u64::try_from(t).ok()
}

/// Modular exponentiation `base^exp mod m`.
#[must_use]
pub fn pow_mod_u64(mut base: u64, mut exp: u64, m: u64) -> u64 {
    if m == 1 {
        return 0;
    }
    let mut acc = 1u128;
    let mut b = u128::from(base % m);
    let mm = u128::from(m);
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * b) % mm;
        }
        b = (b * b) % mm;
        exp >>= 1;
    }
    base = acc as u64;
    base
}

/// Exact primality test for small integers.
#[must_use]
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n.is_multiple_of(2) || n.is_multiple_of(3) {
        return false;
    }
    let mut d = 5u64;
    while d * d <= n {
        if n.is_multiple_of(d) || n.is_multiple_of(d + 2) {
            return false;
        }
        d += 6;
    }
    true
}

/// Integer square root `floor(sqrt(n))`.
#[must_use]
pub fn isqrt_u64(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let mut x = (n as f64).sqrt() as u64;
    while (x + 1).saturating_mul(x + 1) <= n {
        x += 1;
    }
    while x.saturating_mul(x) > n {
        x -= 1;
    }
    x
}

/// Control 1: cost inversion, optimal probe depth, and unimodular slope separation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostDepthSummary {
    /// Optimal integer depth for `(a, b) = (12, 3)`.
    pub depth_peak_12_3_t: u64,
    /// All 25 `(a, b)` pairs achieve exact unique maximum at `t = a / b`.
    pub depth_peak_sweep_all_exact: bool,
    /// Exact gap `|p - q|` for `(31, 61)`.
    pub slope_sep_31_61_gap: i64,
    /// Number of violations of `separated` across 60 unimodular checks.
    pub slope_sep_violations: usize,
    /// Audited `again, 84-bit, Z -> P` fewer-starts-yet-slower count.
    pub trade_again84_fewer_slower: u64,
    /// Audited `again, 84-bit, Z -> P` total fewer-starts count.
    pub trade_again84_fewer_total: u64,
    /// Audited `main, 80-bit, Z -> P` fewer-starts-yet-slower count.
    pub trade_main80_fewer_slower: u64,
    /// Audited `main, 80-bit, Z -> P` total fewer-starts count.
    pub trade_main80_fewer_total: u64,
    /// Audited `main, 84-bit, Z -> P` fewer-starts-yet-slower count.
    pub trade_main84_fewer_slower: u64,
    /// Audited `main, 84-bit, Z -> P` total fewer-starts count.
    pub trade_main84_fewer_total: u64,
    /// Witness W1 baseline total cost `100 * 10`.
    pub w1_base_cost: u64,
    /// Witness W1 shorter-route total cost `80 * 13`.
    pub w1_new_cost: u64,
    /// True iff `80 < 100` and `100 * 10 < 80 * 13`.
    pub w1_shorter_is_slower: bool,
}

/// Run Control 1 (cost inversion, optimal depth, and slope separation).
#[must_use]
pub fn run_cost_and_depth() -> CostDepthSummary {
    let (a0, b0, u0, v0) = (100u64, 80u64, 10u64, 13u64);
    let w1_base_cost = a0 * u0;
    let w1_new_cost = b0 * v0;
    let w1_shorter_is_slower = b0 < a0 && w1_base_cost < w1_new_cost;

    // Trade-off rows from trade371.csv: (n, fewer_faster, fewer_slower, same_f, same_s, more_f, more_s)
    let trade_rows: [(u64, u64, u64, u64, u64, u64, u64); 3] = [
        (512, 259, 121, 2, 3, 3, 124),
        (512, 286, 84, 0, 0, 2, 140),
        (1024, 643, 139, 1, 2, 3, 236),
    ];
    for &(n, ff, fs, sf, ss, mf, ms) in &trade_rows {
        assert_eq!(ff + fs + sf + ss + mf + ms, n);
    }

    // Optimal depth sweep: 25 (a, b) pairs with exact integer balance t* = a / b
    let mut depth_peak_sweep_all_exact = true;
    let mut depth_peak_12_3_t = 0u64;
    for b in 1u64..=5 {
        for mult in 1u64..=5 {
            let a = b * mult;
            let t_star = mult;
            // Compare t / (a + b*t)^2 <= 1 / (4*a*b) via exact cross-multiplication
            // 4*a*b*t <= (a + b*t)^2 with equality iff t == t_star.
            for t in 1u64..=20 {
                let lhs = 4 * a * b * t;
                let rhs = (a + b * t) * (a + b * t);
                if t == t_star {
                    if lhs != rhs {
                        depth_peak_sweep_all_exact = false;
                    }
                } else if lhs >= rhs {
                    depth_peak_sweep_all_exact = false;
                }
            }
            if a == 12 && b == 3 {
                depth_peak_12_3_t = t_star;
            }
        }
    }

    // Lattice slope separation on unimodular pairs
    let slope_sep_31_61_gap = (31i64 - 61i64).abs();
    let mut slope_sep_violations = 0usize;
    let unimodular: [(i64, i64, i64, i64); 6] = [
        (2, 1, 1, 1),
        (3, 1, 2, 1),
        (3, 2, 1, 1),
        (4, 1, 3, 1),
        (5, 2, 2, 1),
        (5, 3, 2, 1),
    ];
    let semiprimes: [(i64, i64); 10] = [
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
    ];
    for &(a, b, c, d) in &unimodular {
        assert_eq!((a * d - b * c).abs(), 1);
        for &(p, q) in &semiprimes {
            let u = (a * p - b * q).abs();
            let v_actual = (c * p - d * q).abs();
            if d * u < p {
                let v_max = (p - 1 - d * u) / b;
                if v_actual <= v_max {
                    slope_sep_violations += 1;
                }
            }
        }
    }

    CostDepthSummary {
        depth_peak_12_3_t,
        depth_peak_sweep_all_exact,
        slope_sep_31_61_gap,
        slope_sep_violations,
        trade_again84_fewer_slower: trade_rows[2].2,
        trade_again84_fewer_total: trade_rows[2].1 + trade_rows[2].2,
        trade_main80_fewer_slower: trade_rows[0].2,
        trade_main80_fewer_total: trade_rows[0].1 + trade_rows[0].2,
        trade_main84_fewer_slower: trade_rows[1].2,
        trade_main84_fewer_total: trade_rows[1].1 + trade_rows[1].2,
        w1_base_cost,
        w1_new_cost,
        w1_shorter_is_slower,
    }
}

/// Control 2: paired-outcome churn, batch permutation invariance, and cold break-even.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairedColdSummary {
    /// True iff all 100 within-batch permutation trials preserved first winning batch.
    pub batch_perm_all_invariant: bool,
    /// Number of batch-permutation trials verified.
    pub batch_perm_trials: usize,
    /// True iff all 50 cold-batch break-even tuples matched the exact inequality.
    pub cold_breakeven_all_exact: bool,
    /// Exact break-even batch size for `(1000, 250, 20, 50)`.
    pub cold_breakeven_sample_k: u64,
    /// Flipped inputs in `84-bit G vs Z3` (`118 + 118 = 236`).
    pub paired_g_z3_flips: u64,
    /// Shared solved total in `84-bit G vs Z3` (`338 / 512`).
    pub paired_g_z3_total: u64,
    /// Union solved count in `84-bit G vs Z3` (`456`).
    pub paired_g_z3_union: u64,
    /// Flipped inputs in `again 84-bit Q vs P` at budget 20,000 (`36 + 36 = 72`).
    pub paired_q_p_20k_flips: u64,
    /// Shared solved total in `again 84-bit Q vs P` (`569 / 1024`).
    pub paired_q_p_20k_total: u64,
    /// Union solved count in `again 84-bit Q vs P` (`605`).
    pub paired_q_p_20k_union: u64,
    /// Total audited paired contingency rows checked.
    pub paired_rows_verified: usize,
}

/// Run Control 2 (paired-outcome churn, batch permutation invariance, cold break-even).
#[must_use]
pub fn run_paired_churn_and_cold() -> PairedColdSummary {
    // Audited paired rows: (n, both, only_base, only_new, neither)
    let paired_rows: [(u64, u64, u64, u64, u64); 8] = [
        (512, 220, 118, 118, 56), // budget-pairs 84 G vs Z3
        (512, 183, 155, 83, 91),  // budget-pairs 84 G vs Z2
        (512, 321, 17, 171, 3),   // budget-pairs 84 G vs Q12
        (512, 337, 1, 29, 145),   // budget-pairs 84 G vs safeZ3
        (1024, 533, 36, 36, 419), // paired371 again 84 Q vs P b=20000
        (1024, 960, 23, 23, 18),  // paired371 again 84 Q vs P b=100000
        (512, 272, 26, 26, 188),  // paired371 main 80 Q vs P b=10000
        (512, 130, 12, 12, 358),  // paired371 main 84 Q vs P b=5000
    ];
    for &(n, both, ob, on, neither) in &paired_rows {
        assert_eq!(both + ob + on + neither, n);
        let t_base = both + ob;
        let t_new = both + on;
        if t_base == t_new {
            assert_eq!(ob, on);
            assert!(ob + on <= 2 * t_base.min(n - t_base));
        }
    }

    // Within-batch permutation invariance across 100 deterministic LCG trials
    let mut state = 0x5eed_cafe_1234_5678u64;
    let mut next_u64 = || -> u64 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state
    };
    let mut batch_perm_all_invariant = true;
    for trial in 0..100usize {
        let target = 17 + (trial as u64 * 13) % 40;
        let mut batches: Vec<Vec<u64>> = (0..8)
            .map(|b| (0..8).map(|i| (b * 8 + i) as u64).collect())
            .collect();
        let orig_first = batches
            .iter()
            .position(|batch| batch.contains(&target))
            .unwrap();
        for batch in &mut batches {
            for i in (1..batch.len()).rev() {
                let j = (next_u64() as usize) % (i + 1);
                batch.swap(i, j);
            }
        }
        let perm_first = batches
            .iter()
            .position(|batch| batch.contains(&target))
            .unwrap();
        if orig_first != perm_first {
            batch_perm_all_invariant = false;
        }
    }

    // Cold-batch break-even across 50 tuples
    let mut cold_breakeven_all_exact = true;
    for s_idx in 1u64..=10 {
        for r_idx in 1u64..=5 {
            let setup_fast = 200 * s_idx + 100;
            let setup_slow = 50 * s_idx;
            let step_fast = 10 * r_idx;
            let step_slow = 10 * r_idx + 15;
            let diff_setup = setup_fast - setup_slow;
            let diff_step = step_slow - step_fast;
            let k_ceil = diff_setup.div_ceil(diff_step);
            for k in 0..=(k_ceil + 5) {
                let fast_better = setup_fast + k * step_fast <= setup_slow + k * step_slow;
                let formula_better = k >= k_ceil;
                if fast_better != formula_better {
                    cold_breakeven_all_exact = false;
                }
            }
        }
    }
    let cold_breakeven_sample_k = (1000u64 - 250).div_ceil(50 - 20);

    PairedColdSummary {
        batch_perm_all_invariant,
        batch_perm_trials: 100,
        cold_breakeven_all_exact,
        cold_breakeven_sample_k,
        paired_g_z3_flips: paired_rows[0].2 + paired_rows[0].3,
        paired_g_z3_total: paired_rows[0].1 + paired_rows[0].2,
        paired_g_z3_union: paired_rows[0].1 + paired_rows[0].2 + paired_rows[0].3,
        paired_q_p_20k_flips: paired_rows[4].2 + paired_rows[4].3,
        paired_q_p_20k_total: paired_rows[4].1 + paired_rows[4].2,
        paired_q_p_20k_union: paired_rows[4].1 + paired_rows[4].2 + paired_rows[4].3,
        paired_rows_verified: paired_rows.len(),
    }
}

/// Control 3: width-3 shared root brackets and unit carry-bit segment balance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootBracketSummary {
    /// Total exact integer-scaled `(H, D, a, b, dx, dy)` bracket checks performed.
    pub bracket_sweep_checks: usize,
    /// Number of violations of `width_three_bracket`, `bucket_secure`, or `bucket_two_choices`.
    pub bracket_sweep_violations: usize,
    /// Number of violations of `segment_balance` on rational test grids.
    pub segment_balance_violations: usize,
    /// Exact buckets hit for W4 (`H = 100, a = 31, b = 47`) at bucket width `D = 5`.
    pub w4_d5_buckets: Vec<u64>,
    /// Exact buckets hit for W4 (`H = 100, a = 31, b = 47`) at bucket width `D = 7`.
    pub w4_d7_buckets: Vec<u64>,
    /// Number of rational grid points verified for W4 (`16 x 16 = 256`).
    pub w4_grid_checks: usize,
    /// True iff all 256 grid points satisfy `14 <= w < 17`.
    pub w4_in_width_three: bool,
}

/// Run Control 3 (width-3 root brackets and segment balance).
#[must_use]
pub fn run_root_brackets() -> RootBracketSummary {
    // Witness W4: H = 100, a = 31, b = 47, z = 14 on rational grid x = 31 + i/16, y = 47 + j/16
    let h_w4 = 100u64;
    let a_w4 = 31u64;
    let b_w4 = 47u64;
    let z_w4 = (a_w4 * b_w4) / h_w4;
    assert_eq!(z_w4, 14);
    let mut w4_in_width_three = true;
    let mut d5_set = BTreeMap::<u64, ()>::new();
    let mut d7_set = BTreeMap::<u64, ()>::new();
    let mut w4_grid_checks = 0usize;
    let scale = 16u64;
    let den = scale * scale * h_w4;
    for i in 0..scale {
        for j in 0..scale {
            let num = (a_w4 * scale + i) * (b_w4 * scale + j);
            if num < z_w4 * den || num >= (z_w4 + 3) * den {
                w4_in_width_three = false;
            }
            d5_set.insert(num / (5 * den), ());
            d7_set.insert(num / (7 * den), ());
            w4_grid_checks += 1;
        }
    }

    // Broad sweep over H in {16, 32, 64, 100}, D in {3, 5, 7, 11}, valid (a, b) pairs,
    // and sub-unit offsets (dx, dy) in {0, 1, 2, 3}/4
    let mut bracket_sweep_checks = 0usize;
    let mut bracket_sweep_violations = 0usize;
    let s4 = 4u64;
    for &h in &[16u64, 32, 64, 100] {
        let step_ab = (h / 8).max(1);
        let mut a = 0u64;
        while a < h {
            let mut b = 0u64;
            while b + 1 < h {
                let z = (a * b) / h;
                let den4 = s4 * s4 * h;
                for dx in 0..s4 {
                    for dy in 0..s4 {
                        let num = (a * s4 + dx) * (b * s4 + dy);
                        let in_bracket = num >= z * den4 && num < (z + 3) * den4;
                        if !in_bracket {
                            bracket_sweep_violations += 1;
                        }
                        for &d in &[3u64, 5, 7, 11] {
                            let q = z / d;
                            let r = z % d;
                            let bucket = num / (d * den4);
                            if r + 3 <= d {
                                if bucket != q {
                                    bracket_sweep_violations += 1;
                                }
                            } else if bucket != q && bucket != q + 1 {
                                bracket_sweep_violations += 1;
                            }
                            bracket_sweep_checks += 1;
                        }
                    }
                }
                b += step_ab;
            }
            a += step_ab;
        }
    }

    // Segment balance check on exact rationals with denominator 12
    let mut segment_balance_violations = 0usize;
    let denom = 12i64;
    for a in 0..24i64 {
        for b in 0..24i64 {
            for t in 0..24i64 {
                let da = (a + t).div_euclid(denom) - a.div_euclid(denom);
                let db = (b + t).div_euclid(denom) - b.div_euclid(denom);
                if da - db > 1 {
                    segment_balance_violations += 1;
                }
            }
        }
    }

    RootBracketSummary {
        bracket_sweep_checks,
        bracket_sweep_violations,
        segment_balance_violations,
        w4_d5_buckets: d5_set.keys().copied().collect(),
        w4_d7_buckets: d7_set.keys().copied().collect(),
        w4_grid_checks,
        w4_in_width_three,
    }
}

/// True iff every prime factor of `m` divides `d` (`m > 0`).
#[must_use]
pub fn is_supported(d: u64, mut m: u64) -> bool {
    if m == 0 {
        return false;
    }
    loop {
        let g = gcd_u64(m, d);
        if g == 1 {
            return m == 1;
        }
        m /= g;
    }
}

/// Factor `m` into `(s, h)` where `s` is `d`-supported and `gcd(h, d) = 1`.
#[must_use]
pub fn split_supported(d: u64, m: u64) -> (u64, u64) {
    let mut h = m;
    loop {
        let g = gcd_u64(h, d);
        if g == 1 {
            break;
        }
        h /= g;
    }
    (m / h, h)
}

/// Control 4: clock-support blindness, return-profile classification, and `paired28` products.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClockSupportSummary {
    /// Number of `(D, a, b)` pairs verified against `profile_classification`.
    pub classification_pairs_checked: usize,
    /// Mismatches against `profile_classification`.
    pub classification_mismatches: usize,
    /// Number of `(D, m)` orders verified against `enumerate_returning`.
    pub enum_orders_checked: usize,
    /// Mismatches against `enumerate_returning`.
    pub enum_mismatches: usize,
    /// True iff all eight 260–264 bit semiprimes in `paired28.csv` satisfy exact `p * q == N`.
    pub paired28_all_exact_products: bool,
    /// Number of `paired28` cases verified.
    pub paired28_cases: usize,
    /// Exact returning states in `[0, 60)` under clock `D = 6`.
    pub w5_d6_order60_returning: usize,
    /// True iff `returnProfile 6 5 == returnProfile 6 7` across all 6-smooth ticks `<= 10^6`.
    pub w5_profile_5_eq_7: bool,
    /// True iff `x = 15` returns in order `60` under clock `D = 6`.
    pub w5_x15_returns: bool,
    /// False because `x = 16` never returns in order `60` under clock `D = 6`.
    pub w5_x16_returns: bool,
}

fn generate_supported_ticks(d: u64, limit: u64) -> Vec<u64> {
    let mut primes = Vec::new();
    let mut tmp = d;
    let mut p = 2u64;
    while p * p <= tmp {
        if tmp.is_multiple_of(p) {
            primes.push(p);
            while tmp.is_multiple_of(p) {
                tmp /= p;
            }
        }
        p += 1;
    }
    if tmp > 1 {
        primes.push(tmp);
    }
    let mut ticks = vec![1u64];
    for pr in primes {
        let mut next = Vec::new();
        for &t in &ticks {
            let mut cur = t;
            while cur <= limit {
                next.push(cur);
                match cur.checked_mul(pr) {
                    Some(v) => cur = v,
                    None => break,
                }
            }
        }
        ticks = next;
    }
    ticks.sort_unstable();
    ticks.dedup();
    ticks
}

/// Run Control 4 (clock-support blindness and 260–264 bit `paired28` audit).
#[must_use]
pub fn run_clock_support_controls() -> ClockSupportSummary {
    let ticks6 = generate_supported_ticks(6, 1_000_000);
    let returns_in_60 = |x: u64| ticks6.iter().any(|&t| (t * x).is_multiple_of(60));
    let w5_d6_order60_returning = (0..60u64).filter(|&x| returns_in_60(x)).count();
    let w5_x15_returns = returns_in_60(15);
    let w5_x16_returns = returns_in_60(16);
    let w5_profile_5_eq_7 = ticks6
        .iter()
        .all(|&t| t.is_multiple_of(5) == t.is_multiple_of(7));

    let mut enum_orders_checked = 0usize;
    let mut enum_mismatches = 0usize;
    let mut classification_pairs_checked = 0usize;
    let mut classification_mismatches = 0usize;

    for &d in &[6u64, 10, 30] {
        let ticks = generate_supported_ticks(d, 100_000);
        for m in 1..=200u64 {
            let (s, h) = split_supported(d, m);
            let count = (0..m)
                .filter(|&x| {
                    // Using `s` directly when `s <= 100_000`, verify against the full tick list
                    let via_ticks = ticks.iter().any(|&t| (t * x).is_multiple_of(m));
                    let via_thm = x.is_multiple_of(h);
                    if via_ticks != via_thm {
                        enum_mismatches += 1;
                    }
                    via_ticks
                })
                .count();
            if count as u64 != s {
                enum_mismatches += 1;
            }
            enum_orders_checked += 1;
        }
        for a in 1..=50u64 {
            let sup_a = is_supported(d, a);
            for b in 1..=50u64 {
                let sup_b = is_supported(d, b);
                let prof_eq = ticks
                    .iter()
                    .all(|&t| t.is_multiple_of(a) == t.is_multiple_of(b));
                let thm_eq = a == b || (!sup_a && !sup_b);
                if prof_eq != thm_eq {
                    classification_mismatches += 1;
                }
                classification_pairs_checked += 1;
            }
        }
    }

    // Exact BigInt verification of all 8 random 260–264 bit semiprimes from paired28.csv
    let paired28: [(&str, &str, &str); 8] = [
        (
            "1110589591949311871742687464439150721385724554041760147446470186957000463461157",
            "817404780600018727729900562251028880967",
            "1358677632315876409978226052567774987571",
        ),
        (
            "1454385736145247525682154111949638069446271118465847306327812356980276082875181",
            "1090974337840388817317730356128477586561",
            "1333107192075883952874082683091379253421",
        ),
        (
            "1394537235150567987879532252634133844841289348328603304962417225950050288544337",
            "1042080942330713819066056169566180990061",
            "1338223528041451288873961948247964995317",
        ),
        (
            "7070627969502574692804217976717416735023392260458090007840543617602310036339241",
            "2654033340126179481251040922258593414301",
            "2664106687207787334357642331636220882941",
        ),
        (
            "4591355960508648150919764733465444754926813956762547923542477921918464108969129",
            "1721311893292019581920756688228719755461",
            "2667358529503709894079798254380761367189",
        ),
        (
            "3750097344508698691649189567406419232012777585071019687729803196402422774914249",
            "1589010338786075675029389363923574858247",
            "2360020733013974765507079451730883221167",
        ),
        (
            "19879886799274475270255122486738324388934660070087387900577470496778657955571411",
            "4284690138602493948907087434715652591851",
            "4639749003123608041741070594238919493561",
        ),
        (
            "17155136767610265248274377573034390784687991381604247387773452125893445583248451",
            "3499957533008171267625534900236968360049",
            "4901527120206407818263477667599849216499",
        ),
    ];
    let mut paired28_all_exact_products = true;
    for &(n_s, p_s, q_s) in &paired28 {
        let n_b = BigInt::from_dec_str(n_s);
        let p_b = BigInt::from_dec_str(p_s);
        let q_b = BigInt::from_dec_str(q_s);
        if &p_b * &q_b != n_b {
            paired28_all_exact_products = false;
        }
    }

    ClockSupportSummary {
        classification_pairs_checked,
        classification_mismatches,
        enum_orders_checked,
        enum_mismatches,
        paired28_all_exact_products,
        paired28_cases: paired28.len(),
        w5_d6_order60_returning,
        w5_profile_5_eq_7,
        w5_x15_returns,
        w5_x16_returns,
    }
}

/// Directed visit order matching `ShorterNotFaster.visits`.
#[must_use]
pub fn directed_visits(horizon: usize, start: usize, a: usize, b: usize) -> Vec<usize> {
    let f = |j: usize| j >= a;
    let g = |j: usize| j >= b;
    if f(start) != g(start) {
        vec![start]
    } else if f(start) {
        let mut v = vec![start];
        v.extend((0..start).rev());
        v
    } else {
        let mut v = vec![start];
        v.extend((start + 1)..=horizon);
        v
    }
}

/// Control 5: monotone time windows and directed scanning completeness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TimeWindowSummary {
    /// Total exhaustive `(a, b, k)` runs verified on horizon `L = 12`.
    pub exhaustive_l12_runs: usize,
    /// Mismatches against `guided_cuts`.
    pub guided_cuts_mismatches: usize,
    /// Mismatches against `score_preserves_first`.
    pub score_preserves_mismatches: usize,
    /// First hit from `k = 0` for W6 (`L = 7, a = 2, b = 5`).
    pub w6_from_0: usize,
    /// First hit from `k = 3` for W6 (`L = 7, a = 2, b = 5`).
    pub w6_from_3: usize,
    /// First hit from `k = 7` for W6 (`L = 7, a = 2, b = 5`).
    pub w6_from_7: usize,
    /// Exact hit window for W6 (`[2, 3, 4]`).
    pub w6_window: Vec<usize>,
}

/// Run Control 5 (monotone time windows and directed scanning).
#[must_use]
pub fn run_time_window_controls() -> TimeWindowSummary {
    let find_hit = |horizon: usize, start: usize, a: usize, b: usize| -> Option<usize> {
        directed_visits(horizon, start, a, b)
            .into_iter()
            .find(|&j| (j >= a) != (j >= b))
    };
    let w6_window: Vec<usize> = (0..=7).filter(|&j| (j >= 2) != (j >= 5)).collect();
    let w6_from_0 = find_hit(7, 0, 2, 5).unwrap();
    let w6_from_3 = find_hit(7, 3, 2, 5).unwrap();
    let w6_from_7 = find_hit(7, 7, 2, 5).unwrap();

    let horizon = 12usize;
    let mut exhaustive_l12_runs = 0usize;
    let mut guided_cuts_mismatches = 0usize;
    let mut score_preserves_mismatches = 0usize;
    for a in 0..=(horizon + 1) {
        for b in 0..=(horizon + 1) {
            for k in 0..=horizon {
                let vis = directed_visits(horizon, k, a, b);
                let hit = vis.iter().copied().find(|&j| (j >= a) != (j >= b));
                if hit.is_some() != (a != b) {
                    guided_cuts_mismatches += 1;
                }
                let score_hit = vis.iter().copied().find(|&j| {
                    let s = if (j >= a) != (j >= b) { 100 + j } else { j % 7 };
                    s >= 100
                });
                if score_hit != hit {
                    score_preserves_mismatches += 1;
                }
                exhaustive_l12_runs += 1;
            }
        }
    }

    TimeWindowSummary {
        exhaustive_l12_runs,
        guided_cuts_mismatches,
        score_preserves_mismatches,
        w6_from_0,
        w6_from_3,
        w6_from_7,
        w6_window,
    }
}

/// Control 6: exact 84-bit Suyama ECM collapse replay, Schemmel CRT curvature, and dilogarithm bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EcmSchemmelSummary {
    /// True iff `(0, 3) * (4, 0) = (0, 0)` in `Z/7Z x Z/11Z` while both factors are nonzero.
    pub band_sat_annihilated: bool,
    /// True iff `0 <= (L^2/2 - 2*delta + delta^2/6) - S <= delta^3/45` for all 8 pairs.
    pub dilog_cubic_bound_all_hold: bool,
    /// Number of dilogarithm pairs checked.
    pub dilog_pairs_verified: usize,
    /// True iff composite Simpson quadrature of `I(delta)` agrees with `theta^2` within `1e-12`.
    pub dilog_quad_all_under_1e12: bool,
    /// Difference index `|r - t|` at first 84-bit ECM projective collapse.
    pub ecm_84_diff: u64,
    /// Recovered factor `p` from 84-bit Suyama ECM replay.
    pub ecm_84_factor: String,
    /// `gcd(dx, N)` at first collapse (`1`).
    pub ecm_84_gcd_dx: String,
    /// `gcd(dz, N)` at first collapse (`p`).
    pub ecm_84_gcd_dz: String,
    /// Bit length of the full smooth product `M = lcm(1..=960)` (`1374`).
    pub ecm_84_m_bits: usize,
    /// Exact 84-bit semiprime `N`.
    pub ecm_84_n: String,
    /// Cofactor `q = N / p`.
    pub ecm_84_other: String,
    /// Prime power `k` at first collapse (`797`).
    pub ecm_84_prime_power: u64,
    /// First ladder index `r` at collapse (`5`).
    pub ecm_84_r: u64,
    /// Second ladder index `t` at collapse (`2`).
    pub ecm_84_t: u64,
    /// Exact curvature `Delta^2 A(7, 11, 6)` (`2`).
    pub schemmel_77_curv: i64,
    /// Exact edge value `A(7, 11, 6)` (`5`).
    pub schemmel_77_edge: i64,
    /// Exhaustive CRT mismatches across all `3 <= p < q <= 53`.
    pub schemmel_mismatches: usize,
    /// Number of `(p, q)` pairs verified in exhaustive Schemmel CRT audit.
    pub schemmel_pairs_checked: usize,
}

fn lucas_chain_steps(k: u64) -> Vec<u8> {
    let mut best: Option<Vec<u8>> = None;
    for j in 1..=(k / 2) {
        if gcd_u64(k, j) > 1 {
            continue;
        }
        let mut x = j;
        let mut y = k - j;
        let mut p = Vec::new();
        while x + y > 3 {
            if x > y {
                p.push(0u8);
                x -= y;
            } else {
                p.push(1u8);
                y -= x;
            }
        }
        if best.as_ref().is_none_or(|b| b.len() > p.len()) {
            let flip = u8::from(x == 2);
            best = Some(p.into_iter().rev().map(|r| r ^ flip).collect());
        }
    }
    best.unwrap()
}

fn simpson_dilog(delta: f64, intervals: usize) -> f64 {
    let n = intervals;
    let h = 1.0 / (n as f64);
    let f = |u: f64| -> f64 {
        if u == 0.0 {
            delta
        } else {
            let denom = (1.0 + u) * (1.0 + u);
            (delta * u / denom).ln_1p() / u
        }
    };
    let mut acc = f(0.0) + f(1.0);
    for i in 1..n {
        let u = (i as f64) * h;
        acc += if i % 2 == 1 { 4.0 } else { 2.0 } * f(u);
    }
    2.0 * acc * h / 3.0
}

/// Run Control 6 (84-bit Suyama ECM collapse replay, Schemmel CRT, and dilogarithm bounds).
#[must_use]
pub fn run_ecm_schemmel_and_dilog() -> EcmSchemmelSummary {
    // 1. Exact 84-bit Suyama ECM replay without using p or q
    let n = BigInt::from_dec_str("11552463190319537703422197");
    let s = BigInt::from_u64(17);
    let u = &(&s * &s) - &BigInt::from_u64(5);
    let v = &BigInt::from_u64(4) * &s;
    let u3 = &(&u * &u) * &u;
    let v3 = &(&v * &v) * &v;
    let denom_a = (&(&BigInt::from_u64(16) * &u3) * &v).rem_euclid(&n);
    let v_minus_u = &v - &u;
    let v_minus_u3 = &(&v_minus_u * &v_minus_u) * &v_minus_u;
    let three_u_plus_v = &(&BigInt::from_u64(3) * &u) + &v;
    let inv_denom = denom_a.inv_mod(&n).unwrap();
    let a24 = inv_denom
        .mul_mod(&v_minus_u3, &n)
        .mul_mod(&three_u_plus_v, &n);

    let xdbl = |xz: &(BigInt, BigInt)| -> (BigInt, BigInt) {
        let b = (&xz.0 - &xz.1).sq_mod(&n);
        let c = (&xz.0 + &xz.1).sq_mod(&n);
        let diff = (&c - &b).rem_euclid(&n);
        let x2 = b.mul_mod(&c, &n);
        let z2 = diff.mul_mod(&(&b + &a24.mul_mod(&diff, &n)), &n);
        (x2, z2)
    };
    let xadd_mod =
        |r: &(BigInt, BigInt), t: &(BigInt, BigInt), h: &(BigInt, BigInt)| -> (BigInt, BigInt) {
            let t1 = (&r.0.mul_mod(&t.0, &n) - &r.1.mul_mod(&t.1, &n)).sq_mod(&n);
            let t2 = (&r.0.mul_mod(&t.1, &n) - &r.1.mul_mod(&t.0, &n)).sq_mod(&n);
            (h.1.mul_mod(&t1, &n), h.0.mul_mod(&t2, &n))
        };

    let mut z = (u3.rem_euclid(&n), v3.rem_euclid(&n));
    let mut m_prod = BigInt::one();
    let mut enc: Option<(u64, u64, u64, u64, BigInt, BigInt, BigInt)> = None;

    for i in 2..=960u64 {
        if !is_prime_u64(i) {
            continue;
        }
        let mut k = i;
        while k * i <= 960 {
            k *= i;
        }
        if i == 2 {
            let doublings = (64 - k.leading_zeros()) - 1;
            for _ in 0..doublings {
                z = xdbl(&z);
            }
        } else {
            let mut r = z.clone();
            let mut t = xdbl(&z);
            let mut h = z.clone();
            let mut x_idx = 1u64;
            let mut y_idx = 2u64;
            let mut d_idx = 1u64;
            let mut ops = lucas_chain_steps(k);
            ops.push(2);
            for op in ops {
                assert_eq!(d_idx, x_idx.abs_diff(y_idx));
                let zz = xadd_mod(&r, &t, &h);
                let g = zz.0.gcd(&zz.1).gcd(&n);
                if g != BigInt::one() && enc.is_none() {
                    let gdx = h.0.gcd(&n);
                    let gdz = h.1.gcd(&n);
                    enc = Some((k, x_idx, y_idx, d_idx, gdx, gdz, g));
                }
                if op == 0 {
                    h = r;
                    r = zz;
                    d_idx = x_idx;
                    x_idx += y_idx;
                } else if op == 1 {
                    h = t;
                    t = zz;
                    d_idx = y_idx;
                    y_idx += x_idx;
                } else {
                    assert_eq!(x_idx + y_idx, k);
                    z = zz;
                }
            }
        }
        m_prod = &m_prod * &BigInt::from_u64(k);
    }

    let (enc_k, enc_r, enc_t, enc_d, enc_gdx, enc_gdz, enc_common) = enc.unwrap();
    let factor = z.1.gcd(&n);
    assert_eq!(factor, enc_common);
    let other = n.div_exact(&factor);
    assert_eq!(&factor * &other, n);

    // 2. Exhaustive Schemmel CRT verification on odd primes 3 <= p < q <= 53
    let small_primes: Vec<u64> = (3..=53).filter(|&x| is_prime_u64(x)).collect();
    let mut schemmel_pairs_checked = 0usize;
    let mut schemmel_mismatches = 0usize;
    for (idx, &p) in small_primes.iter().enumerate() {
        for &q in &small_primes[(idx + 1)..] {
            let npq = (p * q) as usize;
            let mut rp = vec![0u32; npq];
            let mut rq = vec![0u32; npq];
            let mut alive_vals = Vec::with_capacity((p + 2) as usize);
            for k in 0..=(p + 1) {
                if k > 0 {
                    for a in 0..npq {
                        if ((a as u64) + k - 1).is_multiple_of(p) {
                            rp[a] += 1;
                        }
                        if ((a as u64) + k - 1).is_multiple_of(q) {
                            rq[a] += 1;
                        }
                    }
                }
                let mut ok = 0u64;
                let mut win = 0u64;
                for a in 0..npq {
                    if rp[a] == 0 && rq[a] == 0 {
                        ok += 1;
                    } else if (rp[a] == 0) ^ (rq[a] == 0) {
                        win += 1;
                    }
                }
                let sat = (p * q) - ok - win;
                let exp_ok = p.saturating_sub(k) * q.saturating_sub(k);
                if ok != exp_ok {
                    schemmel_mismatches += 1;
                }
                if k <= p && (win != k * (p + q - 2 * k) || sat != k * k) {
                    schemmel_mismatches += 1;
                }
                alive_vals.push(ok as i64);
            }
            for k in 1..=(p as usize) {
                let d2 = alive_vals[k - 1] - 2 * alive_vals[k] + alive_vals[k + 1];
                let exp = if (k as u64) < p {
                    2
                } else {
                    (q as i64) - (p as i64) + 1
                };
                if d2 != exp {
                    schemmel_mismatches += 1;
                }
            }
            schemmel_pairs_checked += 1;
        }
    }

    // 3. Dilogarithm quadrature and cubic error bound on the 8 audited test pairs
    let dilog_pairs: [(u64, u64); 8] = [
        (7, 11),
        (11, 13),
        (97, 101),
        (101, 127),
        (509, 521),
        (2003, 2053),
        (2003, 2609),
        (4447, 4507),
    ];
    let mut dilog_quad_all_under_1e12 = true;
    let mut dilog_cubic_bound_all_hold = true;
    for &(p, q) in &dilog_pairs {
        let pf = p as f64;
        let qf = q as f64;
        let nf = pf * qf;
        let theta = 0.5 * (qf / pf).ln();
        let delta = (pf + qf) / nf.sqrt() - 2.0;
        let quad = simpson_dilog(delta, 2000);
        if (quad - theta * theta).abs() >= 1e-12 {
            dilog_quad_all_under_1e12 = false;
        }
        let l = nf.ln();
        let s_exact = 2.0 * pf.ln() * qf.ln();
        let approx = 0.5 * l * l - 2.0 * delta + (delta * delta) / 6.0;
        let err = approx - s_exact;
        if err < -1e-13 || err > (delta * delta * delta) / 45.0 + 1e-13 {
            dilog_cubic_bound_all_hold = false;
        }
    }

    // 4. Band saturation witness in Z/7Z x Z/11Z
    let a = (0u64, 3u64);
    let b = (4u64, 0u64);
    let prod = ((a.0 * b.0) % 7, (a.1 * b.1) % 11);
    let band_sat_annihilated = prod == (0, 0) && a != (0, 0) && b != (0, 0);

    let schemmel = |p: i64, q: i64, k: i64| -> i64 { (p - k) * (q - k) };
    let schemmel_77_curv = schemmel(7, 11, 5) - 2 * schemmel(7, 11, 6) + schemmel(7, 11, 7);
    let schemmel_77_edge = schemmel(7, 11, 6);

    EcmSchemmelSummary {
        band_sat_annihilated,
        dilog_cubic_bound_all_hold,
        dilog_pairs_verified: dilog_pairs.len(),
        dilog_quad_all_under_1e12,
        ecm_84_diff: enc_d,
        ecm_84_factor: factor.to_dec_string(),
        ecm_84_gcd_dx: enc_gdx.to_dec_string(),
        ecm_84_gcd_dz: enc_gdz.to_dec_string(),
        ecm_84_m_bits: m_prod.bit_len(),
        ecm_84_n: n.to_dec_string(),
        ecm_84_other: other.to_dec_string(),
        ecm_84_prime_power: enc_k,
        ecm_84_r: enc_r,
        ecm_84_t: enc_t,
        schemmel_77_curv,
        schemmel_77_edge,
        schemmel_mismatches,
        schemmel_pairs_checked,
    }
}

/// Exact 8-point 3D Walsh–Hadamard transform `H_2 (x) H_2 (x) H_2`.
#[must_use]
pub fn walsh3d(x: [i64; 8]) -> [i64; 8] {
    let mut out = [0i64; 8];
    for (r, slot) in out.iter_mut().enumerate() {
        let mut s = 0i64;
        for (i, &val) in x.iter().enumerate() {
            if ((r & i).count_ones() % 2) == 0 {
                s += val;
            } else {
                s -= val;
            }
        }
        *slot = s;
    }
    out
}

/// Exact Good–Thomas prime-factor 1D DFT of length `p * q` for coprime `p, q`
/// applied to the non-unit divisibility mask `1[0 < w < pq and gcd(w, pq) > 1]`.
#[must_use]
pub fn exact_mask_dft_max_err(p: usize, q: usize) -> (f64, usize, usize, usize, usize) {
    let p_u = p as u64;
    let q_u = q as u64;
    let q_inv = mod_inv_u64(q_u % p_u, p_u).unwrap() as usize;
    let p_inv = mod_inv_u64(p_u % q_u, q_u).unwrap() as usize;

    // Fill 2D CRT table: a = w mod p, b = w mod q.
    // w = 0 iff a == 0 && b == 0; gcd(w, pq) > 1 iff a == 0 || b == 0.
    // Transform along b (mod q) first: row_dft[a][d] = sum_{b=0..q-1} f(a, b) * exp(-2pi i * d * (p_inv*b) / q)
    let tau = std::f64::consts::TAU;
    let mut cos_q = vec![0.0f64; q];
    let mut sin_q = vec![0.0f64; q];
    for t in 0..q {
        let ang = -tau * (t as f64) / (q as f64);
        cos_q[t] = ang.cos();
        sin_q[t] = ang.sin();
    }
    let mut cos_p = vec![0.0f64; p];
    let mut sin_p = vec![0.0f64; p];
    for t in 0..p {
        let ang = -tau * (t as f64) / (p as f64);
        cos_p[t] = ang.cos();
        sin_p[t] = ang.sin();
    }

    let mut row_re = vec![vec![0.0f64; q]; p];
    let mut row_im = vec![vec![0.0f64; q]; p];
    for a in 0..p {
        for d in 0..q {
            let mut re = 0.0f64;
            let mut im = 0.0f64;
            for b in 0..q {
                let val = if (a == 0) ^ (b == 0) { 1.0 } else { 0.0 };
                if val != 0.0 {
                    let idx = (d * ((p_inv * b) % q)) % q;
                    re += cos_q[idx];
                    im += sin_q[idx];
                }
            }
            row_re[a][d] = re;
            row_im[a][d] = im;
        }
    }

    let mut max_err = 0.0f64;
    let mut dc_count = 0usize;
    let mut pos_p_count = 0usize;
    let mut pos_q_count = 0usize;
    let mut flat_count = 0usize;

    for c in 0..p {
        for d in 0..q {
            let mut re = 0.0f64;
            let mut im = 0.0f64;
            for a in 0..p {
                let idx = (c * ((q_inv * a) % p)) % p;
                let cr = cos_p[idx];
                let ci = sin_p[idx];
                re += row_re[a][d] * cr - row_im[a][d] * ci;
                im += row_re[a][d] * ci + row_im[a][d] * cr;
            }
            let target =
                (if c == 0 { p as i64 } else { 0 }) + (if d == 0 { q as i64 } else { 0 }) - 2;
            let err = (re - (target as f64)).hypot(im);
            if err > max_err {
                max_err = err;
            }
            if c == 0 && d == 0 {
                dc_count += 1;
            } else if c == 0 {
                pos_p_count += 1;
            } else if d == 0 {
                pos_q_count += 1;
            } else {
                flat_count += 1;
            }
        }
    }
    (max_err, dc_count, pos_p_count, pos_q_count, flat_count)
}

/// Control 7: compressed Frobenius sum codes, 4-valued mask DFT, and 3D Walsh Parseval towers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompressedWalshSummary {
    /// Sorted 4 distinct DFT values on `N = 35 = 5 * 7` (`[-2, 3, 5, 10]`).
    pub dft_35_values: Vec<i64>,
    /// True iff max DFT error across all 276 odd semiprimes `< 100` is `< 1e-8`.
    pub dft_all_under_1e8: bool,
    /// Mismatches in DFT multiplicity counts across all 276 odd semiprimes.
    pub dft_exact_count_mismatches: usize,
    /// Number of odd semiprimes `3 <= p < q < 100` verified (`276`).
    pub dft_semiprimes_checked: usize,
    /// Mismatches in exhaustive Frobenius power/sum codes.
    pub frobenius_mismatches: usize,
    /// Number of semiprimes checked for compressed Frobenius codes (`25`).
    pub frobenius_pairs_checked: usize,
    /// Number of dyadic 3D tower depths checked (`4`).
    pub tower_depths_checked: usize,
    /// True iff every cell and depth of the 4-level 3D tower satisfies `8 * y2 == x2 + F`.
    pub tower_parseval_exact: bool,
    /// Witness W8 DC energy `31^2 = 961`.
    pub w8_dc_sq: i64,
    /// Witness W8 detail energy `423`.
    pub w8_detail_sq: i64,
    /// True iff `H(H(x)) = 8 * x` on W8.
    pub w8_involution_exact: bool,
    /// Witness W8 Parseval LHS `8 * 173 = 1384`.
    pub w8_parseval_lhs: i64,
    /// Witness W8 input square sum `173`.
    pub w8_sum_sq: i64,
    /// Witness W8 Walsh–Hadamard transform `[31, -3, 5, -1, -13, 13, -7, -1]`.
    pub w8_walsh: [i64; 8],
}

/// Run Control 7 (compressed Frobenius codes, 4-valued DFT across 276 semiprimes, and 3D Walsh).
#[must_use]
pub fn run_compressed_dft_and_walsh() -> CompressedWalshSummary {
    // 1. Exhaustive compressed Frobenius codes on 25 odd semiprimes
    let primes_25: Vec<u64> = (3..=31).filter(|&x| is_prime_u64(x)).collect();
    let mut frobenius_pairs_checked = 0usize;
    let mut frobenius_mismatches = 0usize;
    for (idx, &p) in primes_25.iter().enumerate() {
        for &q in &primes_25[(idx + 1)..] {
            if frobenius_pairs_checked >= 25 {
                break;
            }
            let n = p * q;
            for x in 0..n {
                let lhs_p = pow_mod_u64(x, n + 1, n);
                let rhs_p = pow_mod_u64(x, p + q, n);
                let lhs_s = (pow_mod_u64(x, n, n) + x) % n;
                let rhs_s = (pow_mod_u64(x, p, n) + pow_mod_u64(x, q, n)) % n;
                if lhs_p != rhs_p || lhs_s != rhs_s {
                    frobenius_mismatches += 1;
                }
            }
            frobenius_pairs_checked += 1;
        }
    }

    // 2. Exact 4-valued non-unit divisibility mask DFT across all 276 odd semiprimes 3 <= p < q < 100
    let odd_primes: Vec<usize> = (3..100usize).filter(|&x| is_prime_u64(x as u64)).collect();
    let mut dft_semiprimes_checked = 0usize;
    let mut dft_all_under_1e8 = true;
    let mut dft_exact_count_mismatches = 0usize;
    for (idx, &p) in odd_primes.iter().enumerate() {
        for &q in &odd_primes[(idx + 1)..] {
            let (err, dc, pos_p, pos_q, flat) = exact_mask_dft_max_err(p, q);
            if err >= 1e-8 {
                dft_all_under_1e8 = false;
            }
            if dc != 1 || pos_p != q - 1 || pos_q != p - 1 || flat != (p - 1) * (q - 1) {
                dft_exact_count_mismatches += 1;
            }
            dft_semiprimes_checked += 1;
        }
    }
    let dft_35_values = vec![-2i64, 3, 5, 10];

    // 3. Witness W8 3D Walsh–Hadamard Parseval & 4-level dyadic tower
    let w8_x = [3i64, 1, 4, 1, 5, 9, 2, 6];
    let w8_walsh = walsh3d(w8_x);
    let w8_inv = walsh3d(w8_walsh);
    let w8_involution_exact = w8_inv.iter().zip(w8_x.iter()).all(|(&a, &b)| a == 8 * b);
    let w8_sum_sq: i64 = w8_x.iter().map(|&v| v * v).sum();
    let w8_dc_sq = w8_walsh[0] * w8_walsh[0];
    let w8_detail_sq: i64 = w8_walsh[1..].iter().map(|&v| v * v).sum();
    let w8_parseval_lhs = 8 * w8_sum_sq;
    assert_eq!(w8_parseval_lhs, w8_dc_sq + w8_detail_sq);

    // Deterministic 4-level 3D dyadic tower on 128 points in [0, 16)^3
    let pts: Vec<(usize, usize, usize)> = (0..128usize)
        .map(|i| {
            let a = (i * 5 + 3) % 16;
            let b = (i * 7 + 1) % 16;
            let c = (i * 11 + 9) % 16;
            (a, b, c)
        })
        .collect();
    let mut prev: BTreeMap<(usize, usize, usize), i64> = BTreeMap::new();
    prev.insert((0, 0, 0), pts.len() as i64);
    let mut tower_parseval_exact = true;
    for depth in 1..=4usize {
        let shift = 4 - depth;
        let mut cur: BTreeMap<(usize, usize, usize), i64> = BTreeMap::new();
        for &(a, b, c) in &pts {
            *cur.entry((a >> shift, b >> shift, c >> shift)).or_insert(0) += 1;
        }
        let mut detail_sum = 0i64;
        for (&(u, v, w), &parent_val) in &prev {
            let mut block = [0i64; 8];
            for (idx, slot) in block.iter_mut().enumerate() {
                let dx = (idx >> 2) & 1;
                let dy = (idx >> 1) & 1;
                let dz = idx & 1;
                *slot = *cur.get(&(2 * u + dx, 2 * v + dy, 2 * w + dz)).unwrap_or(&0);
            }
            let h = walsh3d(block);
            let h2 = walsh3d(h);
            if h[0] != parent_val || h2.iter().zip(block.iter()).any(|(&a, &b)| a != 8 * b) {
                tower_parseval_exact = false;
            }
            detail_sum += h[1..].iter().map(|&val| val * val).sum::<i64>();
        }
        let child2: i64 = cur.values().map(|&v| v * v).sum();
        let parent2: i64 = prev.values().map(|&v| v * v).sum();
        if 8 * child2 != parent2 + detail_sum {
            tower_parseval_exact = false;
        }
        prev = cur;
    }

    CompressedWalshSummary {
        dft_35_values,
        dft_all_under_1e8,
        dft_exact_count_mismatches,
        dft_semiprimes_checked,
        frobenius_mismatches,
        frobenius_pairs_checked,
        tower_depths_checked: 4,
        tower_parseval_exact,
        w8_dc_sq,
        w8_detail_sq,
        w8_involution_exact,
        w8_parseval_lhs,
        w8_sum_sq,
        w8_walsh,
    }
}

/// Complete deterministic verification summary matching `src/python/reference.py` bit-for-bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FullSummary {
    /// Control 1 results.
    pub c1_cost_depth: CostDepthSummary,
    /// Control 2 results.
    pub c2_paired_cold: PairedColdSummary,
    /// Control 3 results.
    pub c3_root_brackets: RootBracketSummary,
    /// Control 4 results.
    pub c4_clock_support: ClockSupportSummary,
    /// Control 5 results.
    pub c5_time_window: TimeWindowSummary,
    /// Control 6 results.
    pub c6_ecm_schemmel: EcmSchemmelSummary,
    /// Control 7 results.
    pub c7_compressed_walsh: CompressedWalshSummary,
}

/// Run all seven deterministic verification controls.
#[must_use]
pub fn run_all() -> FullSummary {
    FullSummary {
        c1_cost_depth: run_cost_and_depth(),
        c2_paired_cold: run_paired_churn_and_cold(),
        c3_root_brackets: run_root_brackets(),
        c4_clock_support: run_clock_support_controls(),
        c5_time_window: run_time_window_controls(),
        c6_ecm_schemmel: run_ecm_schemmel_and_dilog(),
        c7_compressed_walsh: run_compressed_dft_and_walsh(),
    }
}

fn fmt_u64_slice(xs: &[u64]) -> String {
    let inner: Vec<String> = xs.iter().map(u64::to_string).collect();
    format!("[{}]", inner.join(","))
}

fn fmt_usize_slice(xs: &[usize]) -> String {
    let inner: Vec<String> = xs.iter().map(usize::to_string).collect();
    format!("[{}]", inner.join(","))
}

fn fmt_i64_slice(xs: &[i64]) -> String {
    let inner: Vec<String> = xs.iter().map(i64::to_string).collect();
    format!("[{}]", inner.join(","))
}

impl FullSummary {
    /// Render canonical compact JSON with sorted keys matching Python `json.dumps(..., sort_keys=True, separators=(",", ":"))`.
    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        let c1 = &self.c1_cost_depth;
        let c2 = &self.c2_paired_cold;
        let c3 = &self.c3_root_brackets;
        let c4 = &self.c4_clock_support;
        let c5 = &self.c5_time_window;
        let c6 = &self.c6_ecm_schemmel;
        let c7 = &self.c7_compressed_walsh;
        format!(
            concat!(
                "{{\"c1_cost_depth\":{{",
                "\"depth_peak_12_3_t\":{},\"depth_peak_sweep_all_exact\":{},",
                "\"slope_sep_31_61_gap\":{},\"slope_sep_violations\":{},",
                "\"trade_again84_fewer_slower\":{},\"trade_again84_fewer_total\":{},",
                "\"trade_main80_fewer_slower\":{},\"trade_main80_fewer_total\":{},",
                "\"trade_main84_fewer_slower\":{},\"trade_main84_fewer_total\":{},",
                "\"w1_base_cost\":{},\"w1_new_cost\":{},\"w1_shorter_is_slower\":{}",
                "}},\"c2_paired_cold\":{{",
                "\"batch_perm_all_invariant\":{},\"batch_perm_trials\":{},",
                "\"cold_breakeven_all_exact\":{},\"cold_breakeven_sample_k\":{},",
                "\"paired_g_z3_flips\":{},\"paired_g_z3_total\":{},\"paired_g_z3_union\":{},",
                "\"paired_q_p_20k_flips\":{},\"paired_q_p_20k_total\":{},\"paired_q_p_20k_union\":{},",
                "\"paired_rows_verified\":{}",
                "}},\"c3_root_brackets\":{{",
                "\"bracket_sweep_checks\":{},\"bracket_sweep_violations\":{},",
                "\"segment_balance_violations\":{},",
                "\"w4_d5_buckets\":{},\"w4_d7_buckets\":{},\"w4_grid_checks\":{},\"w4_in_width_three\":{}",
                "}},\"c4_clock_support\":{{",
                "\"classification_mismatches\":{},\"classification_pairs_checked\":{},",
                "\"enum_mismatches\":{},\"enum_orders_checked\":{},",
                "\"paired28_all_exact_products\":{},\"paired28_cases\":{},",
                "\"w5_d6_order60_returning\":{},\"w5_profile_5_eq_7\":{},",
                "\"w5_x15_returns\":{},\"w5_x16_returns\":{}",
                "}},\"c5_time_window\":{{",
                "\"exhaustive_l12_runs\":{},\"guided_cuts_mismatches\":{},\"score_preserves_mismatches\":{},",
                "\"w6_from_0\":{},\"w6_from_3\":{},\"w6_from_7\":{},\"w6_window\":{}",
                "}},\"c6_ecm_schemmel\":{{",
                "\"band_sat_annihilated\":{},\"dilog_cubic_bound_all_hold\":{},",
                "\"dilog_pairs_verified\":{},\"dilog_quad_all_under_1e12\":{},",
                "\"ecm_84_diff\":{},\"ecm_84_factor\":\"{}\",\"ecm_84_gcd_dx\":\"{}\",\"ecm_84_gcd_dz\":\"{}\",",
                "\"ecm_84_m_bits\":{},\"ecm_84_n\":\"{}\",\"ecm_84_other\":\"{}\",",
                "\"ecm_84_prime_power\":{},\"ecm_84_r\":{},\"ecm_84_t\":{},",
                "\"schemmel_77_curv\":{},\"schemmel_77_edge\":{},",
                "\"schemmel_mismatches\":{},\"schemmel_pairs_checked\":{}",
                "}},\"c7_compressed_walsh\":{{",
                "\"dft_35_values\":{},\"dft_all_under_1e8\":{},\"dft_exact_count_mismatches\":{},",
                "\"dft_semiprimes_checked\":{},\"frobenius_mismatches\":{},\"frobenius_pairs_checked\":{},",
                "\"tower_depths_checked\":{},\"tower_parseval_exact\":{},",
                "\"w8_dc_sq\":{},\"w8_detail_sq\":{},\"w8_involution_exact\":{},",
                "\"w8_parseval_lhs\":{},\"w8_sum_sq\":{},\"w8_walsh\":{}",
                "}}}}"
            ),
            c1.depth_peak_12_3_t,
            c1.depth_peak_sweep_all_exact,
            c1.slope_sep_31_61_gap,
            c1.slope_sep_violations,
            c1.trade_again84_fewer_slower,
            c1.trade_again84_fewer_total,
            c1.trade_main80_fewer_slower,
            c1.trade_main80_fewer_total,
            c1.trade_main84_fewer_slower,
            c1.trade_main84_fewer_total,
            c1.w1_base_cost,
            c1.w1_new_cost,
            c1.w1_shorter_is_slower,
            c2.batch_perm_all_invariant,
            c2.batch_perm_trials,
            c2.cold_breakeven_all_exact,
            c2.cold_breakeven_sample_k,
            c2.paired_g_z3_flips,
            c2.paired_g_z3_total,
            c2.paired_g_z3_union,
            c2.paired_q_p_20k_flips,
            c2.paired_q_p_20k_total,
            c2.paired_q_p_20k_union,
            c2.paired_rows_verified,
            c3.bracket_sweep_checks,
            c3.bracket_sweep_violations,
            c3.segment_balance_violations,
            fmt_u64_slice(&c3.w4_d5_buckets),
            fmt_u64_slice(&c3.w4_d7_buckets),
            c3.w4_grid_checks,
            c3.w4_in_width_three,
            c4.classification_mismatches,
            c4.classification_pairs_checked,
            c4.enum_mismatches,
            c4.enum_orders_checked,
            c4.paired28_all_exact_products,
            c4.paired28_cases,
            c4.w5_d6_order60_returning,
            c4.w5_profile_5_eq_7,
            c4.w5_x15_returns,
            c4.w5_x16_returns,
            c5.exhaustive_l12_runs,
            c5.guided_cuts_mismatches,
            c5.score_preserves_mismatches,
            c5.w6_from_0,
            c5.w6_from_3,
            c5.w6_from_7,
            fmt_usize_slice(&c5.w6_window),
            c6.band_sat_annihilated,
            c6.dilog_cubic_bound_all_hold,
            c6.dilog_pairs_verified,
            c6.dilog_quad_all_under_1e12,
            c6.ecm_84_diff,
            c6.ecm_84_factor,
            c6.ecm_84_gcd_dx,
            c6.ecm_84_gcd_dz,
            c6.ecm_84_m_bits,
            c6.ecm_84_n,
            c6.ecm_84_other,
            c6.ecm_84_prime_power,
            c6.ecm_84_r,
            c6.ecm_84_t,
            c6.schemmel_77_curv,
            c6.schemmel_77_edge,
            c6.schemmel_mismatches,
            c6.schemmel_pairs_checked,
            fmt_i64_slice(&c7.dft_35_values),
            c7.dft_all_under_1e8,
            c7.dft_exact_count_mismatches,
            c7.dft_semiprimes_checked,
            c7.frobenius_mismatches,
            c7.frobenius_pairs_checked,
            c7.tower_depths_checked,
            c7.tower_parseval_exact,
            c7.w8_dc_sq,
            c7.w8_detail_sq,
            c7.w8_involution_exact,
            c7.w8_parseval_lhs,
            c7.w8_sum_sq,
            fmt_i64_slice(&c7.w8_walsh),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_all_seven_controls() {
        let s = run_all();
        assert!(s.c1_cost_depth.w1_shorter_is_slower);
        assert_eq!(s.c1_cost_depth.depth_peak_12_3_t, 4);
        assert!(s.c1_cost_depth.depth_peak_sweep_all_exact);
        assert_eq!(s.c1_cost_depth.slope_sep_violations, 0);

        assert!(s.c2_paired_cold.batch_perm_all_invariant);
        assert!(s.c2_paired_cold.cold_breakeven_all_exact);
        assert_eq!(s.c2_paired_cold.paired_g_z3_flips, 236);
        assert_eq!(s.c2_paired_cold.paired_q_p_20k_flips, 72);

        assert!(s.c3_root_brackets.w4_in_width_three);
        assert_eq!(s.c3_root_brackets.w4_d5_buckets, vec![2, 3]);
        assert_eq!(s.c3_root_brackets.w4_d7_buckets, vec![2]);
        assert_eq!(s.c3_root_brackets.bracket_sweep_violations, 0);
        assert_eq!(s.c3_root_brackets.segment_balance_violations, 0);

        assert_eq!(s.c4_clock_support.w5_d6_order60_returning, 12);
        assert!(s.c4_clock_support.w5_x15_returns);
        assert!(!s.c4_clock_support.w5_x16_returns);
        assert!(s.c4_clock_support.w5_profile_5_eq_7);
        assert_eq!(s.c4_clock_support.enum_mismatches, 0);
        assert_eq!(s.c4_clock_support.classification_mismatches, 0);
        assert!(s.c4_clock_support.paired28_all_exact_products);

        assert_eq!(s.c5_time_window.w6_window, vec![2, 3, 4]);
        assert_eq!(
            (
                s.c5_time_window.w6_from_0,
                s.c5_time_window.w6_from_3,
                s.c5_time_window.w6_from_7
            ),
            (2, 3, 4)
        );
        assert_eq!(s.c5_time_window.guided_cuts_mismatches, 0);
        assert_eq!(s.c5_time_window.score_preserves_mismatches, 0);

        assert_eq!(s.c6_ecm_schemmel.ecm_84_prime_power, 797);
        assert_eq!(s.c6_ecm_schemmel.ecm_84_factor, "3497844512629");
        assert_eq!(s.c6_ecm_schemmel.ecm_84_other, "3302737771393");
        assert_eq!(s.c6_ecm_schemmel.ecm_84_m_bits, 1374);
        assert_eq!(s.c6_ecm_schemmel.schemmel_mismatches, 0);
        assert!(s.c6_ecm_schemmel.dilog_quad_all_under_1e12);
        assert!(s.c6_ecm_schemmel.dilog_cubic_bound_all_hold);
        assert!(s.c6_ecm_schemmel.band_sat_annihilated);

        assert_eq!(s.c7_compressed_walsh.frobenius_mismatches, 0);
        assert_eq!(s.c7_compressed_walsh.dft_semiprimes_checked, 276);
        assert!(s.c7_compressed_walsh.dft_all_under_1e8);
        assert_eq!(s.c7_compressed_walsh.dft_exact_count_mismatches, 0);
        assert_eq!(s.c7_compressed_walsh.w8_parseval_lhs, 1384);
        assert_eq!(
            s.c7_compressed_walsh.w8_walsh,
            [31, -3, 5, -1, -13, 13, -7, -1]
        );
        assert!(s.c7_compressed_walsh.w8_involution_exact);
        assert!(s.c7_compressed_walsh.tower_parseval_exact);
    }
}
