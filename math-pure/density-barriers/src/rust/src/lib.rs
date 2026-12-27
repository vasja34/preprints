//! Zero-dependency computational controls for *Universal Density Barriers for
//! Small-Map Integer Factorization and Monotone Predictors in an Absolute Shtuka*.
//!
//! Every routine uses exact integer or rational-scaled arithmetic (`u64`/`u128`/`i128`)
//! except for floating-point DFT / asymptotic comparisons explicitly bounded against
//! closed-form analytic envelopes.

/// Prime modulus `10^9 + 7` used for exact finite-field rank and Gram determinant checks.
pub const MOD_P: u64 = 1_000_000_007;

/// The seven CRT axes `(64, 3, 5, 7, 11, 13, 17)` whose product is `M = 16_336_320`.
pub const CRT_MODULI: [usize; 7] = [64, 3, 5, 7, 11, 13, 17];

/// Twelve landmark balanced semiprimes spanning `N = 35` through `N = 118_515_151`.
pub const LANDMARK_SEMIPRIMES: [(u64, u64); 12] = [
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
];

/// Greatest common divisor of two `u64` integers.
#[must_use]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Greatest common divisor of two `u128` integers.
#[must_use]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Modular exponentiation `base^exp mod modulus` using `u128` intermediates.
#[must_use]
pub fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    if modulus == 1 {
        return 0;
    }
    let mut acc: u128 = 1;
    let mut b: u128 = u128::from(base % modulus);
    let m = u128::from(modulus);
    base %= modulus;
    let _ = base;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * b) % m;
        }
        b = (b * b) % m;
        exp >>= 1;
    }
    acc as u64
}

/// Modular exponentiation `base^exp mod modulus` for `u128` bases and moduli.
#[must_use]
pub fn mod_pow_u128(mut base: u128, mut exp: u128, modulus: u128) -> u128 {
    if modulus == 1 {
        return 0;
    }
    let mut acc: u128 = 1;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod_u128(acc, base, modulus);
        }
        base = mul_mod_u128(base, base, modulus);
        exp >>= 1;
    }
    acc
}

/// Overflow-safe `(a * b) % m` for `u128` operands via Russian peasant multiplication.
#[must_use]
pub fn mul_mod_u128(mut a: u128, mut b: u128, m: u128) -> u128 {
    a %= m;
    b %= m;
    let mut res: u128 = 0;
    while b > 0 {
        if b & 1 == 1 {
            res = if res >= m - a { res - (m - a) } else { res + a };
        }
        a = if a >= m - a { a - (m - a) } else { a + a };
        b >>= 1;
    }
    res
}

/// Modular inverse of `a` modulo prime `MOD_P` via Fermat's little theorem.
#[must_use]
pub fn mod_inv_p(a: u64) -> u64 {
    assert!(!a.is_multiple_of(MOD_P), "cannot invert zero modulo MOD_P");
    mod_pow(a, MOD_P - 2, MOD_P)
}

/// Extended Euclidean modular inverse of `a` modulo coprime `m`.
#[must_use]
pub fn mod_inv_u64(a: u64, m: u64) -> u64 {
    let mut t: i128 = 0;
    let mut new_t: i128 = 1;
    let mut r: i128 = i128::from(m);
    let mut new_r: i128 = i128::from(a % m);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    assert_eq!(r, 1, "a and m must be coprime");
    if t < 0 {
        t += i128::from(m);
    }
    t as u64
}

/// Ceiling of `sqrt(n)` for `u64`.
#[must_use]
pub fn ceil_isqrt(n: u64) -> u64 {
    let r = n.isqrt();
    if r * r == n { r } else { r + 1 }
}

/// Sieve of Eratosthenes returning all primes `<= limit`.
#[must_use]
pub fn sieve_primes(limit: usize) -> Vec<usize> {
    if limit < 2 {
        return Vec::new();
    }
    let mut is_prime = vec![true; limit + 1];
    is_prime[0] = false;
    is_prime[1] = false;
    let mut i = 2;
    while i * i <= limit {
        if is_prime[i] {
            let mut j = i * i;
            while j <= limit {
                is_prime[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    is_prime
        .into_iter()
        .enumerate()
        .filter_map(|(idx, ok)| ok.then_some(idx))
        .collect()
}

/// Jacobi symbol `(a / n)` for odd `n >= 1`, returning `-1`, `0`, or `1`.
#[must_use]
pub fn jacobi(mut a: i64, mut n: u64) -> i64 {
    assert!(n >= 1 && n % 2 == 1, "Jacobi modulus must be positive odd");
    a = a.rem_euclid(n as i64);
    let mut result = 1_i64;
    while a != 0 {
        while a % 2 == 0 {
            a /= 2;
            let r = n % 8;
            if r == 3 || r == 5 {
                result = -result;
            }
        }
        let a_u = a as u64;
        if a_u % 4 == 3 && n % 4 == 3 {
            result = -result;
        }
        a = (n % a_u) as i64;
        n = a_u;
    }
    if n == 1 { result } else { 0 }
}

/// Exact witness-count matrix `C_m(w, s)` for modulus `m`.
#[must_use]
pub fn raw_count_matrix(m: usize) -> Vec<Vec<u64>> {
    let m_u64 = m as u64;
    let mut mat = vec![vec![0_u64; m]; m];
    for (w, row) in mat.iter_mut().enumerate() {
        for (s, cell) in row.iter_mut().enumerate() {
            let mut count = 0_u64;
            for u in 0..m {
                let g = gcd_u64(gcd_u64(u as u64, s as u64), m_u64);
                if g == 1 && (u * s) % m == (u * u + w) % m {
                    count += 1;
                }
            }
            *cell = count;
        }
    }
    mat
}

/// Binary admissibility matrix `A_m(w, s) = 1[C_m(w, s) > 0]`.
#[must_use]
pub fn raw_binary_matrix(m: usize) -> Vec<Vec<u64>> {
    raw_count_matrix(m)
        .into_iter()
        .map(|row| row.into_iter().map(|v| u64::from(v > 0)).collect())
        .collect()
}

/// Exact Gaussian elimination modulo `MOD_P`, returning `(rank, determinant_mod_p)`.
#[must_use]
pub fn rank_and_det_mod_p(matrix: &[Vec<u64>]) -> (usize, u64) {
    let rows = matrix.len();
    if rows == 0 {
        return (0, 1);
    }
    let cols = matrix[0].len();
    let mut a: Vec<Vec<u64>> = matrix
        .iter()
        .map(|r| r.iter().map(|&x| x % MOD_P).collect())
        .collect();
    let mut rank = 0;
    let mut det = 1_u64;
    for j in 0..cols {
        if rank == rows {
            break;
        }
        let Some(piv) = (rank..rows).find(|&i| a[i][j] != 0) else {
            continue;
        };
        if piv != rank {
            a.swap(rank, piv);
            det = (MOD_P - det) % MOD_P;
        }
        let pivot_val = a[rank][j];
        det = ((u128::from(det) * u128::from(pivot_val)) % u128::from(MOD_P)) as u64;
        let inv = mod_inv_p(pivot_val);
        for i in (rank + 1)..rows {
            if a[i][j] != 0 {
                let factor = ((u128::from(inv) * u128::from(a[i][j])) % u128::from(MOD_P)) as u64;
                let piv_row = a[rank].clone();
                for (cell, &pv) in a[i].iter_mut().zip(piv_row.iter()) {
                    let sub = ((u128::from(factor) * u128::from(pv)) % u128::from(MOD_P)) as u64;
                    *cell = (*cell + MOD_P - sub) % MOD_P;
                }
            }
        }
        rank += 1;
    }
    (rank, det)
}

/// Cyclic left shift of a slice by `k mod len`.
#[must_use]
pub fn cyclic_shift(v: &[u64], k: usize) -> Vec<u64> {
    let n = v.len();
    let s = k % n;
    let mut out = Vec::with_capacity(n);
    out.extend_from_slice(&v[s..]);
    out.extend_from_slice(&v[..s]);
    out
}

/// Dyadic harmonic-order bands present in a 64-entry row `f`.
#[must_use]
pub fn mod64_dyadic_bands(f: &[u64]) -> Vec<usize> {
    assert_eq!(f.len(), 64);
    let mut bands = vec![1];
    for p in [2, 4, 8, 16, 32, 64] {
        let half = p / 2;
        let active = (0..half).any(|j| {
            let s1: u64 = f[j..].iter().step_by(p).sum();
            let s2: u64 = f[j + half..].iter().step_by(p).sum();
            s1 != s2
        });
        if active {
            bands.push(p);
        }
    }
    bands
}

/// Per-axis invariants for either `A_m` (`binary = true`) or `C_m` (`binary = false`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxisReport {
    /// Local modulus `m`.
    pub modulus: usize,
    /// Matrix rank over `F_{MOD_P}` (matching exact `Q`-rank).
    pub rank: usize,
    /// Total nonzero entries in the `m x m` matrix.
    pub nnz: u64,
    /// Gram determinant modulo `MOD_P` across distinct scaled tables.
    pub gram_det_mod_p: u64,
    /// Number of distinct scaled tables (`33` for `64`, `m` for odd primes).
    pub distinct_tables: u64,
    /// Number of unit-scaled tables (`phi(m)`).
    pub unit_tables: u64,
    /// Minimum row nonzero count.
    pub min_row_nnz: u64,
    /// Maximum row nonzero count.
    pub max_row_nnz: u64,
}

/// Compute exact local invariants on all seven CRT axes.
#[must_use]
pub fn crt_axes_report(binary: bool) -> Vec<AxisReport> {
    let mut out = Vec::with_capacity(CRT_MODULI.len());
    for &m in &CRT_MODULI {
        let z = if binary {
            raw_binary_matrix(m)
        } else {
            raw_count_matrix(m)
        };
        let (rank, _) = rank_and_det_mod_p(&z);
        let loc: Vec<usize> = (0..m)
            .filter(|&x| m != 64 || x == 0 || x % 2 == 1)
            .collect();
        let mut g_mat = vec![vec![0_u64; m]; m];
        for i in 0..m {
            for j in 0..m {
                let dot: u64 = z[i].iter().zip(z[j].iter()).map(|(&a, &b)| a * b).sum();
                g_mat[i][j] = dot % MOD_P;
            }
        }
        let mut gram = vec![vec![0_u64; loc.len()]; loc.len()];
        for (ri, &i) in loc.iter().enumerate() {
            for (cj, &j) in loc.iter().enumerate() {
                let mut sum = 0_u64;
                for k in 0..m {
                    sum = (sum + g_mat[(k * i) % m][(k * j) % m]) % MOD_P;
                }
                gram[ri][cj] = sum;
            }
        }
        let (gram_rank, gram_det) = rank_and_det_mod_p(&gram);
        assert_eq!(gram_rank, loc.len());
        assert_ne!(gram_det, 0);

        if m == 64 {
            let selected = [1_usize, 3, 5];
            let mut shifts = Vec::with_capacity(selected.len() * m);
            for &w in &selected {
                for j in 0..m {
                    shifts.push(cyclic_shift(&z[w], j));
                }
            }
            assert_eq!(rank_and_det_mod_p(&shifts).0, m);
        } else {
            let shifts: Vec<Vec<u64>> = (0..m).map(|j| cyclic_shift(&z[1], j)).collect();
            assert_eq!(rank_and_det_mod_p(&shifts).0, m);
        }

        let row_nnz: Vec<u64> = z
            .iter()
            .map(|row| row.iter().filter(|&&v| v > 0).count() as u64)
            .collect();
        let nnz: u64 = row_nnz.iter().sum();
        let min_row_nnz = *row_nnz.iter().min().unwrap_or(&0);
        let max_row_nnz = *row_nnz.iter().max().unwrap_or(&0);
        let unit_tables = loc
            .iter()
            .filter(|&&x| gcd_u64(x as u64, m as u64) == 1)
            .count() as u64;

        out.push(AxisReport {
            modulus: m,
            rank,
            nnz,
            gram_det_mod_p: gram_det,
            distinct_tables: loc.len() as u64,
            unit_tables,
            min_row_nnz,
            max_row_nnz,
        });
    }
    out
}

/// Evaluate polynomial `c[0] + c[1]*x + ... + c[d]*x^d` at `x`.
#[must_use]
pub fn eval_poly(x: i128, coeffs: &[i128]) -> i128 {
    let mut acc = 0_i128;
    for &c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

/// Homogenized polynomial evaluation `sum_{i=0}^d c[i] * a^i * b^{d + 1 - i}`.
#[must_use]
pub fn hom_poly(a: i128, b: i128, coeffs: &[i128]) -> i128 {
    let mut acc = 0_i128;
    let mut b_pow = 1_i128;
    for &c in coeffs.iter().rev() {
        b_pow *= b;
        acc = c * b_pow + a * acc;
    }
    acc
}

/// Verify `q`-elimination: if `m | (u*p - v*q)` and `m | F(p*q)`, then `m | R_F(p)`.
#[must_use]
pub fn verify_elimination_witness(
    m: i128,
    p: i128,
    q: i128,
    u: i128,
    v: i128,
    coeffs: &[i128],
) -> bool {
    let d = u * p - v * q;
    let f_val = eval_poly(p * q, coeffs);
    let r_val = hom_poly(u * p * p, v, coeffs);
    d % m == 0 && f_val % m == 0 && r_val % m == 0
}

/// Result of an exact small-map reachability sweep on balanced primes in `[x_lo, 2*x_lo]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmallMapSweepRow {
    /// Lower dyadic endpoint `X`.
    pub scale_x: usize,
    /// Total distinct prime pairs `(p, q)` with `X <= p < q <= 2X`.
    pub total_pairs: u64,
    /// Pairs reachable by the bounded dictionary/neighbor small map.
    pub reachable_pairs: u64,
}

/// Factor an integer into distinct prime divisors.
fn distinct_prime_divisors(mut n: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut d = 2_u64;
    while d * d <= n {
        if n.is_multiple_of(d) {
            out.push(d);
            while n.is_multiple_of(d) {
                n /= d;
            }
        }
        d = if d == 2 { 3 } else { d + 2 };
    }
    if n > 1 {
        out.push(n);
    }
    out
}

/// Balanced-semiprime small-map reachability sweep on up to 48 evenly spaced primes in `[scale_x, 2*scale_x]`
/// (exhaustive at `scale_x = 256`, 48-prime sample for `scale_x >= 1024`) with fixed `U = 2`, `K_0 = 1`,
/// prime dictionary `{2, 3, 5}`, and neighbors `F(N) in {N - 1, N + 1}`.
#[must_use]
pub fn small_map_sweep(scale_x: usize) -> SmallMapSweepRow {
    let all_in_band: Vec<u64> = sieve_primes(2 * scale_x)
        .into_iter()
        .filter(|&p| p >= scale_x)
        .map(|p| p as u64)
        .collect();
    let primes: Vec<u64> = if all_in_band.len() <= 48 {
        all_in_band
    } else {
        let len = all_in_band.len();
        (0..48).map(|i| all_in_band[(i * (len - 1)) / 47]).collect()
    };
    let mut total_pairs = 0_u64;
    let mut reachable_pairs = 0_u64;
    let base_primes = [2_u64, 3, 5];

    for (i, &p) in primes.iter().enumerate() {
        for &q in &primes[(i + 1)..] {
            total_pairs += 1;
            let n = p * q;
            let mut allowed = base_primes.to_vec();
            allowed.extend(distinct_prime_divisors(n - 1));
            allowed.extend(distinct_prime_divisors(n + 1));
            allowed.sort_unstable();
            allowed.dedup();

            let mut hit = false;
            'pairs: for u in 1_u64..=2 {
                for v in 1_u64..=2 {
                    let up = u * p;
                    let vq = v * q;
                    let diff = up.abs_diff(vq);
                    if diff == 0 {
                        continue;
                    }
                    // Maximal allowed-smooth part M dividing diff.
                    let mut m = 1_u64;
                    let mut rem = diff;
                    for &ell in &allowed {
                        while rem.is_multiple_of(ell) {
                            rem /= ell;
                            m *= ell;
                        }
                    }
                    let t = up + vq;
                    let z = (4_u128 * u128::from(u) * u128::from(v) * u128::from(n)).isqrt() as u64;
                    let gap = t - z;
                    let bound = 2_u128 * u128::from(m) * u128::from(m);
                    if u128::from(gap) <= bound {
                        hit = true;
                        break 'pairs;
                    }
                }
            }
            if hit {
                reachable_pairs += 1;
            }
        }
    }

    SmallMapSweepRow {
        scale_x,
        total_pairs,
        reachable_pairs,
    }
}

/// Maximal local clock divisor `D = 2^(1 + [N ≡ 3 mod 4]) * 3^[N ≡ 2 mod 3]`.
#[must_use]
pub fn local_clock_divisor(n: u64) -> u64 {
    2 * if n % 4 == 3 { 2 } else { 1 } * if n % 3 == 2 { 3 } else { 1 }
}

/// Landmark semiprime summary combining shell index, local clock, and elimination data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LandmarkRow {
    /// Smaller prime `p`.
    pub p: u64,
    /// Larger prime `q`.
    pub q: u64,
    /// Product `N = p * q`.
    pub n: u64,
    /// Ceiling root `H = ceil(sqrt(N))`.
    pub h_root: u64,
    /// Fermat offset `J = (p + q)/2 - H`.
    pub j_offset: u64,
    /// Shell index `K = floor(sqrt(J))`.
    pub shell_k: u64,
    /// Public exponent `C = (N + 1)/2 - H`.
    pub c_pub: u64,
    /// Maximal local clock divisor `D`.
    pub clock_d: u64,
}

/// Compute exact shell and clock invariants for all twelve landmark semiprimes.
#[must_use]
pub fn landmark_table() -> Vec<LandmarkRow> {
    LANDMARK_SEMIPRIMES
        .iter()
        .map(|&(p, q)| {
            let n = p * q;
            let h_root = ceil_isqrt(n);
            let t = (p + q) / 2;
            let j_offset = t - h_root;
            let shell_k = j_offset.isqrt();
            let c_pub = n.div_ceil(2) - h_root;
            let clock_d = local_clock_divisor(n);
            assert!((c_pub - j_offset).is_multiple_of(clock_d));
            assert_eq!(mod_pow(2, c_pub, n), mod_pow(2, j_offset, n));
            LandmarkRow {
                p,
                q,
                n,
                h_root,
                j_offset,
                shell_k,
                c_pub,
                clock_d,
            }
        })
        .collect()
}

/// Exhaustively verify `D | (C - J)` and `2^C ≡ 2^J (mod N)` over all distinct odd
/// prime pairs `3 < p < q` with `p * q <= max_n`. Returns count of checked semiprimes.
#[must_use]
pub fn verify_clock_sweep(max_n: u64) -> u64 {
    let primes: Vec<u64> = sieve_primes((max_n / 5) as usize)
        .into_iter()
        .filter(|&p| p > 3)
        .map(|p| p as u64)
        .collect();
    let mut checked = 0_u64;
    for (i, &p) in primes.iter().enumerate() {
        for &q in &primes[(i + 1)..] {
            let n = p * q;
            if n > max_n {
                break;
            }
            let h = ceil_isqrt(n);
            let j = (p + q) / 2 - h;
            let c = n.div_ceil(2) - h;
            let d = local_clock_divisor(n);
            assert!((c - j).is_multiple_of(d));
            assert_eq!(mod_pow(2, c, n), mod_pow(2, j, n));
            checked += 1;
        }
    }
    checked
}

/// Unique two-table CRT address decomposition: returns `(a, b, kappa)` with
/// `a < u`, `b < v`, `kappa <= ceil(w_len / (u*v))`, and `s + u*v = a*v + b*u + kappa*u*v`.
#[must_use]
pub fn two_table_crt_decompose(u: u64, v: u64, w_len: u64, s: u64) -> (u64, u64, u64) {
    assert!(u > 0 && v > 0 && gcd_u64(u, v) == 1 && w_len >= 1 && s < w_len);
    let l = u * v;
    let inv_v = mod_inv_u64(v, u);
    let inv_u = mod_inv_u64(u, v);
    let a = ((s % u) * inv_v) % u;
    let b = ((s % v) * inv_u) % v;
    let t = a * v + b * u;
    let kappa = if t / l == 0 { s / l + 1 } else { s / l };
    assert!(kappa <= w_len.div_ceil(l));
    assert_eq!(s + l, t + kappa * l);
    (a, b, kappa)
}

/// Check modulo-`N^2` lift erasure: `(a + b*N)^N ≡ a^N (mod N^2)`.
#[must_use]
pub fn check_mod_n2_erasure(a: u64, b: u64, n: u64) -> bool {
    let n2 = u128::from(n) * u128::from(n);
    let lhs = mod_pow_u128(
        u128::from(a) + u128::from(b) * u128::from(n),
        u128::from(n),
        n2,
    );
    let rhs = mod_pow_u128(u128::from(a), u128::from(n), n2);
    lhs == rhs
}

/// Verify Haar flatness `|L - R|/(L + R) <= 1/(2k)` and exact uniform-half TV distance.
#[must_use]
pub fn check_haar_and_tv(
    period_vals: &[u64],
    a: usize,
    b: usize,
    h: usize,
) -> (u64, u64, u64, u64) {
    let p = period_vals.len();
    assert!(p > 0 && h >= p);
    let period_mass: u64 = period_vals.iter().sum();
    assert!(period_mass > 0);
    let l_mass: u64 = (0..h).map(|i| period_vals[(a + i) % p]).sum();
    let r_mass: u64 = (0..h).map(|i| period_vals[(b + i) % p]).sum();
    let k = (h / p) as u64;
    let diff = l_mass.abs_diff(r_mass);
    assert!(diff <= period_mass);
    assert!(2 * k * diff <= l_mass + r_mass);
    let r = h % p;
    let mut tv_l1_num = 0_u64;
    for x in 0..p {
        let c1 = i64::from(x < r);
        let c2 = i64::from(((x + p - r) % p) < r);
        tv_l1_num += (c1 - c2).unsigned_abs();
    }
    assert_eq!(tv_l1_num, 2 * (r.min(p - r) as u64));
    (l_mass, r_mass, tv_l1_num, 2 * h as u64)
}

/// Exact early-hit constant `C_c = 8*(c + 2*sqrt(c) + 3) / (pi^2 * (1 + sqrt(c))^2)`.
#[must_use]
pub fn early_hit_constant(c: f64) -> f64 {
    let sc = c.sqrt();
    8.0 * (c + 2.0 * sc + 3.0) / (std::f64::consts::PI * std::f64::consts::PI * (1.0 + sc).powi(2))
}

/// Exact census of early-hit events `E_B(T)` on up to 100 evenly spaced sorted prime pairs
/// `p < q` in `[3X/4, X)`.
#[must_use]
pub fn early_hit_census(x: usize, b_param: u64, t_values: &[u64]) -> (u64, Vec<u64>) {
    let lo = (3 * x).div_ceil(4);
    let all_in_band: Vec<u64> = sieve_primes(x.saturating_sub(1))
        .into_iter()
        .filter(|&p| p >= lo)
        .map(|p| p as u64)
        .collect();
    let primes: Vec<u64> = if all_in_band.len() <= 100 {
        all_in_band
    } else {
        let len = all_in_band.len();
        (0..100)
            .map(|i| all_in_band[(i * (len - 1)) / 99])
            .collect()
    };
    let max_t = *t_values.iter().max().unwrap_or(&0);
    let mut reduced: Vec<(u64, u64)> = Vec::new();
    for b in 1..=max_t {
        let a_hi = (4 * b) / 3;
        for a in b..=a_hi {
            if gcd_u64(a, b) == 1 {
                reduced.push((a, b));
            }
        }
    }
    let mut hits = vec![0_u64; t_values.len()];
    let mut total = 0_u64;
    let bp1 = u128::from(b_param + 1);
    let bp1_sq = bp1 * bp1;

    for (i, &p) in primes.iter().enumerate() {
        for &q in &primes[(i + 1)..] {
            total += 1;
            let mut best_b: Option<u64> = None;
            for &(a, b) in &reduced {
                // |a - b*(q/p)| <= sqrt(q/p)/(B+1)  <=>  (a*p - b*q)^2 * (B+1)^2 <= p * q
                let ap = u128::from(a) * u128::from(p);
                let bq = u128::from(b) * u128::from(q);
                let diff = ap.abs_diff(bq);
                if diff * diff * bp1_sq <= u128::from(p) * u128::from(q) {
                    best_b = Some(match best_b {
                        Some(prev) => prev.min(b),
                        None => b,
                    });
                }
            }
            if let Some(mb) = best_b {
                for (slot, &t_cap) in hits.iter_mut().zip(t_values.iter()) {
                    if mb <= t_cap {
                        *slot += 1;
                    }
                }
            }
        }
    }
    (total, hits)
}

/// Exact Walsh–Weil DFT verification for `f(a) = (chi_N(a) + chi_N(a + 1) + chi_N(a) * chi_N(a + 1)) / 3` (`r = 2, D = 2`)
/// on an odd semiprime `N = p * q`: returns `(max_nonzero_coeff, analytic_bound)`.
#[must_use]
pub fn walsh_weil_dft_check(p: u64, q: u64) -> (f64, f64) {
    let n = p * q;
    let n_usize = n as usize;
    let vals: Vec<f64> = (0..n)
        .map(|a| {
            let s1 = jacobi(a as i64, n);
            let s2 = jacobi((a + 1) as i64, n);
            // Bounded observable F(s1, s2) = (s1 + s2 + s1*s2)/3 in [-1, 1]
            ((s1 + s2 + s1 * s2) as f64) / 3.0
        })
        .collect();
    let two_pi_over_n = 2.0 * std::f64::consts::PI / (n as f64);
    let mut max_abs = 0.0_f64;
    for k in 1..n_usize {
        let mut re = 0.0_f64;
        let mut im = 0.0_f64;
        for (a, &v) in vals.iter().enumerate() {
            let theta = two_pi_over_n * ((k * a) % n_usize) as f64;
            re += v * theta.cos();
            im -= v * theta.sin();
        }
        let mag = (re * re + im * im).sqrt() / (n as f64);
        if mag > max_abs {
            max_abs = mag;
        }
    }
    // D = 2, r = 2 => 2*D*(1/p + 1/q) + 2^(r/2) * D^2 / sqrt(N)
    let bound = 4.0 * (1.0 / (p as f64) + 1.0 / (q as f64)) + 8.0 / (n as f64).sqrt();
    assert!(max_abs <= bound + 1e-12);
    (max_abs, bound)
}

/// Exact non-invertible spectral mass `B_N = sum_{gcd(k, N) > 1} |chi_N_hat(k)|^4`
/// computed directly from the DFT power spectrum `b_k = |chi_N_hat(k)|^2` of the Jacobi symbol modulo `N`.
#[must_use]
pub fn jacobi_squareful_mass(n: u64) -> f64 {
    let n_usize = n as usize;
    let vals: Vec<f64> = (0..n).map(|a| jacobi(a as i64, n) as f64).collect();
    let two_pi_over_n = 2.0 * std::f64::consts::PI / (n as f64);
    let mut mass = 0.0_f64;
    for k in 1..n_usize {
        if gcd_u64(k as u64, n) == 1 {
            continue;
        }
        let mut re = 0.0_f64;
        let mut im = 0.0_f64;
        for (a, &v) in vals.iter().enumerate() {
            let theta = two_pi_over_n * ((k * a) % n_usize) as f64;
            re += v * theta.cos();
            im -= v * theta.sin();
        }
        let bk = (re * re + im * im) / ((n as f64) * (n as f64));
        mass += bk * bk;
    }
    mass
}

/// Multiply two elements of the rank-6 cubic-quadratic algebra
/// `A = (Z/NZ)[z, w] / (z^3 - 3z - 1, w^2 - 2)` in basis `[1, z, z^2, w, zw, z^2 w]`.
fn mul_rank6(a: [u64; 6], b: [u64; 6], modulus: u64) -> [u64; 6] {
    let m = u128::from(modulus);
    let mulz = |p: &[u64], q: &[u64]| -> [u64; 3] {
        let mut c = [0_u128; 5];
        for i in 0..3 {
            for j in 0..3 {
                c[i + j] = (c[i + j] + u128::from(p[i]) * u128::from(q[j])) % m;
            }
        }
        // z^4 = 3z^2 + z, z^3 = 3z + 1
        c[1] = (c[1] + c[4]) % m;
        c[2] = (c[2] + 3 * c[4]) % m;
        c[0] = (c[0] + c[3]) % m;
        c[1] = (c[1] + 3 * c[3]) % m;
        [c[0] as u64, c[1] as u64, c[2] as u64]
    };
    let r00 = mulz(&a[0..3], &b[0..3]);
    let r11 = mulz(&a[3..6], &b[3..6]);
    let r01 = mulz(&a[0..3], &b[3..6]);
    let r10 = mulz(&a[3..6], &b[0..3]);
    let mut out = [0_u64; 6];
    for i in 0..3 {
        out[i] = ((u128::from(r00[i]) + 2 * u128::from(r11[i])) % m) as u64;
        out[3 + i] = ((u128::from(r01[i]) + u128::from(r10[i])) % m) as u64;
    }
    out
}

/// Binary exponentiation in the rank-6 algebra modulo `modulus`.
fn pow_rank6(mut base: [u64; 6], mut exp: u128, modulus: u64) -> [u64; 6] {
    let mut acc = [1_u64, 0, 0, 0, 0, 0];
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_rank6(acc, base, modulus);
        }
        base = mul_rank6(base, base, modulus);
        exp >>= 1;
    }
    acc
}

/// Reproduce the 6397-bit rank-6 algebraic-torus split on `N = 118_515_151 = 10_357 * 11_443`
/// with `a = 0, d = 2, x = 1 + z + w`, returning `(diff_coords, gcd_factor)`.
#[must_use]
pub fn rank6_torus_split_118515151() -> ([u64; 6], u64) {
    let n: u64 = 118_515_151;
    let l: usize = 64 - n.leading_zeros() as usize;
    let b_bound: usize = l * l;
    let mut odd_part = u128::from(n) * u128::from(n) - 1;
    while odd_part.is_multiple_of(2) {
        odd_part /= 2;
    }
    let bound = u128::from(n) * u128::from(n) + u128::from(n) + 1;

    let x = [1, 1, 0, 1, 0, 0];
    let sx = [3, 0, n - 1, 1, 0, 0];
    let tx = [1, 1, 0, n - 1, 0, 0];
    let stx = [3, 0, n - 1, n - 1, 0, 0];

    let mut num = pow_rank6(mul_rank6(x, stx, n), odd_part, n);
    let mut den = pow_rank6(mul_rank6(sx, tx, n), odd_part, n);

    for ell in sieve_primes(b_bound).into_iter().filter(|&p| p >= 3) {
        let ell_u = ell as u128;
        let mut pe = 1_u128;
        while pe * ell_u <= bound {
            pe *= ell_u;
        }
        num = pow_rank6(num, pe, n);
        den = pow_rank6(den, pe, n);
    }

    let mut diff = [0_u64; 6];
    let mut g = n;
    for i in 0..6 {
        diff[i] = (num[i] + n - den[i]) % n;
        g = gcd_u64(g, diff[i]);
    }
    (diff, g)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crt_axes_match_exact_global_invariants() {
        let a_axes = crt_axes_report(true);
        let c_axes = crt_axes_report(false);
        let ranks_a: Vec<usize> = a_axes.iter().map(|r| r.rank).collect();
        let ranks_c: Vec<usize> = c_axes.iter().map(|r| r.rank).collect();
        assert_eq!(ranks_a, vec![11, 2, 3, 4, 6, 7, 9]);
        assert_eq!(ranks_c, vec![11, 2, 3, 4, 6, 7, 9]);

        let total_rank: u64 = a_axes.iter().map(|r| r.rank as u64).product();
        let total_nnz: u128 = a_axes.iter().map(|r| u128::from(r.nnz)).product();
        let total_tables: u64 = a_axes.iter().map(|r| r.distinct_tables).product();
        let total_units: u64 = a_axes.iter().map(|r| r.unit_tables).product();
        assert_eq!(total_rank, 99_792);
        assert_eq!(total_nnz, 2_043_595_008_000);
        assert_eq!(total_tables, 8_423_415);
        assert_eq!(total_units, 2_949_120);

        let min_row: u64 = a_axes.iter().map(|r| r.min_row_nnz).product();
        let max_row: u64 = a_axes.iter().map(|r| r.max_row_nnz).product();
        assert_eq!(min_row, 5_760);
        assert_eq!(max_row, 2_949_120);

        let gram_a: Vec<u64> = a_axes.iter().map(|r| r.gram_det_mod_p).collect();
        assert_eq!(
            gram_a,
            vec![
                468_389_074,
                30,
                36_864,
                122_821_920,
                610_909_382,
                822_798_287,
                852_536_995
            ]
        );
    }

    #[test]
    fn mod64_three_rows_minimal_and_bands() {
        let a64 = raw_binary_matrix(64);
        assert_eq!(mod64_dyadic_bands(&a64[0]), vec![1, 2]);
        assert_eq!(mod64_dyadic_bands(&a64[1]), vec![1, 2, 4, 16, 64]);
        assert_eq!(mod64_dyadic_bands(&a64[3]), vec![1, 2, 4, 8]);
        assert_eq!(mod64_dyadic_bands(&a64[5]), vec![1, 2, 4, 16, 32]);
        for w in 0..64 {
            assert_eq!(mod64_dyadic_bands(&a64[w]), mod64_dyadic_bands(&a64[w % 8]));
        }
        // Any 2 rows miss at least one of {8, 32, 64}.
        for w1 in 0..8 {
            for w2 in 0..8 {
                let mut union = mod64_dyadic_bands(&a64[w1]);
                union.extend(mod64_dyadic_bands(&a64[w2]));
                union.sort_unstable();
                union.dedup();
                assert!(union.len() < 7);
            }
        }
    }

    #[test]
    fn elimination_clock_crt_and_erasure_hold() {
        assert!(verify_elimination_witness(2, 5, 7, 1, 1, &[-1, 1]));
        assert!(verify_elimination_witness(2, 11, 13, 1, 1, &[-1, 1]));
        // Non-unit v = 3 (linear and quadratic neighbors): verifies true homogenization b^{d+1-i}.
        assert_eq!(hom_poly(25, 3, &[-3, 1]), 48);
        assert!(verify_elimination_witness(16, 5, 7, 1, 3, &[-3, 1]));
        assert_eq!(hom_poly(25, 3, &[-9, 0, 1]), 1_632);
        assert!(verify_elimination_witness(16, 5, 7, 1, 3, &[-9, 0, 1]));
        assert_eq!(landmark_table().len(), 12);
        let checked = verify_clock_sweep(20_000);
        assert!(checked > 2_000);
        for s in 0..500 {
            let (a, b, k) = two_table_crt_decompose(15, 11, 500, s);
            assert!(a < 15 && b < 11 && k <= 500_u64.div_ceil(165));
            assert_eq!(s + 165, a * 11 + b * 15 + k * 165);
        }
        assert!(check_mod_n2_erasure(2, 1, 15));
        assert!(check_mod_n2_erasure(19, 7, 77));
    }

    #[test]
    fn haar_walsh_jacobi_and_rank6_torus_hold() {
        let (l, r, tv_num, tv_den) = check_haar_and_tv(&[1, 0, 1, 0, 0, 0], 0, 31, 31);
        assert_eq!((l, r, tv_num, tv_den), (11, 10, 2, 62));

        let c_val = early_hit_constant(0.75);
        assert!((c_val - 1.276_139_625_31).abs() < 1e-9);

        let (max_coeff, bound) = walsh_weil_dft_check(11, 13);
        assert!(max_coeff <= bound);

        let mass_539 = jacobi_squareful_mass(539);
        // Exact B_539 = 10*(36/539)^2 + 60*(1/539)^2 = 13020 / 290521 ≈ 0.044816
        assert!((mass_539 - 13_020.0 / 290_521.0).abs() < 1e-10);
        assert!(mass_539 <= 1.0 / 11.0);
        assert_eq!(jacobi_squareful_mass(35).round() as u64, 0);

        let (diff, g) = rank6_torus_split_118515151();
        assert_eq!(diff, [0, 0, 0, 96_071_532, 54_053_183, 41_966_564]);
        assert_eq!(g, 10_357);
    }
}
