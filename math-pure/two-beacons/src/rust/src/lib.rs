//! Zero-dependency exact controls for *Two Beacons on Frequency One*.
//!
//! Every mathematical claim across all five theorems — divisor spheres and
//! continuous two-phase separation, orthogonal character channels and lag-1
//! variance, harmonic-pair floor and cubic collision energy, two beacons on
//! frequency one (folding law, Bernoulli kernels, even moments, quadratic-ring
//! idempotent, and smooth-order chains), and optimal divisor routes with
//! divisor-free `unpack` and 1-bit tolls — is verified independently in exact
//! integer (`i128`/`u128`) and IEEE-754 arithmetic.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

use std::f64::consts::TAU;

/// Greatest common divisor on `u64` via Euclidean algorithm.
#[must_use]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Greatest common divisor on `u128` via Euclidean algorithm.
#[must_use]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Greatest common divisor of signed `i128` and positive modulus `u64`.
#[must_use]
pub fn gcd_i128_u64(a: i128, n: u64) -> u64 {
    let rem = a.rem_euclid(i128::from(n)) as u64;
    gcd_u64(rem, n)
}

/// Modular exponentiation `base^exp mod m` using `u128` intermediates.
#[must_use]
pub fn pow_mod(mut base: u64, mut exp: u64, m: u64) -> u64 {
    if m == 1 {
        return 0;
    }
    let mut acc: u128 = 1;
    let mut b: u128 = u128::from(base % m);
    let m128 = u128::from(m);
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * b) % m128;
        }
        b = (b * b) % m128;
        exp >>= 1;
    }
    let _ = &mut base;
    acc as u64
}

/// Extended Euclidean modular inverse of `a` modulo `m`, if coprime.
#[must_use]
pub fn mod_inv(a: u64, m: u64) -> Option<u64> {
    let mut t: i128 = 0;
    let mut new_t: i128 = 1;
    let mut r: i128 = i128::from(m);
    let mut new_r: i128 = i128::from(a % m);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    if r != 1 {
        return None;
    }
    Some(t.rem_euclid(i128::from(m)) as u64)
}

/// Jacobi symbol `J(a, n)` for positive odd `n`.
#[must_use]
pub fn jacobi(a_in: i128, mut n: u64) -> i32 {
    assert!(
        n > 0 && n % 2 == 1,
        "Jacobi symbol requires positive odd modulus"
    );
    let mut a = a_in.rem_euclid(i128::from(n)) as u64;
    let mut sign = 1i32;
    while a != 0 {
        while a.is_multiple_of(2) {
            a /= 2;
            if matches!(n % 8, 3 | 5) {
                sign = -sign;
            }
        }
        if a % 4 == 3 && n % 4 == 3 {
            sign = -sign;
        }
        (a, n) = (n % a, a);
    }
    if n == 1 { sign } else { 0 }
}

/// Smallest integer `c >= 2` with `J(c, n) = -1` (divisor-free public unit).
#[must_use]
pub fn first_neg_jacobi(n: u64) -> u64 {
    let mut c = 2u64;
    while c < n {
        if jacobi(i128::from(c), n) == -1 {
            return c;
        }
        c += 1;
    }
    panic!("No unit with Jacobi symbol -1 found for modulus {n}");
}

/// Sieve all primes up to `limit` inclusive.
#[must_use]
pub fn sieve_primes(limit: usize) -> Vec<u64> {
    if limit < 2 {
        return Vec::new();
    }
    let mut is_prime = vec![true; limit + 1];
    is_prime[0] = false;
    is_prime[1] = false;
    let mut p = 2usize;
    while p * p <= limit {
        if is_prime[p] {
            let mut m = p * p;
            while m <= limit {
                is_prime[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    (2..=limit)
        .filter(|&i| is_prime[i])
        .map(|i| i as u64)
        .collect()
}

/// All distinct odd semiprimes `n = p * q <= bound` with `min_prime <= p < q`.
#[must_use]
pub fn odd_semiprimes(min_prime: u64, bound: u64) -> Vec<(u64, u64, u64)> {
    let primes = sieve_primes((bound / min_prime) as usize);
    let mut out = Vec::new();
    for (i, &p) in primes.iter().enumerate() {
        if p < min_prime {
            continue;
        }
        for &q in &primes[i + 1..] {
            if let Some(n) = p.checked_mul(q) {
                if n <= bound {
                    out.push((n, p, q));
                } else {
                    break;
                }
            } else {
                break;
            }
        }
    }
    out.sort_unstable();
    out
}

/// Pillar 1 summary: divisor spheres and continuous two-phase separation.
#[derive(Debug, Clone, PartialEq)]
pub struct SphereSummary {
    /// Total `(N, d)` threshold checks verified (`2 <= N <= 512`, `1 <= d <= 512`).
    pub threshold_pairs: usize,
    /// Number of continuous two-phase `(N, scale)` checks verified (`2 <= N <= 512`).
    pub arc_checks: usize,
    /// Alien peak counts at `N = 77` for scales `(0.75, 1.50, 4.00)` of `η*(77)`.
    pub n77_leaks: [usize; 3],
    /// Maximum alien peak height at `N = 77` for scales `(0.75, 1.50, 4.00)`.
    pub n77_max_heights: [f64; 3],
    /// Maximum absolute error of normalized second-moment product recovery across semiprimes.
    pub moment_max_err: f64,
}

/// Candidate continuous two-phase hyperbolic peaks for `(n, eta)`.
#[must_use]
pub fn arc_candidates(n: u64, eta: f64) -> Vec<(u64, f64, f64)> {
    let nf = n as f64;
    let lo = (nf * (-2.0 * eta).exp()).floor().max(1.0) as u64;
    let hi = (nf * (2.0 * eta).exp()).ceil() as u64;
    let mut peaks = Vec::new();
    for m in lo..=hi {
        let z = 1.0 - (m as f64 / nf).ln().abs() / (2.0 * eta);
        if z <= 0.0 {
            continue;
        }
        let lim = (m as f64).sqrt().floor() as u64;
        for a in 1..=lim {
            if !m.is_multiple_of(a) {
                continue;
            }
            let b = m / a;
            let c = ((b as f64) / (a as f64)).ln() / 2.0;
            peaks.push((m, -c, z));
            if a != b {
                peaks.push((m, c, z));
            }
        }
    }
    peaks
}

/// Run Pillar 1 sweeps: divisor threshold, continuous `η*(N)` sharpness, and `μ_2` recovery.
#[must_use]
pub fn run_sphere_sweep() -> SphereSummary {
    let mut threshold_pairs = 0usize;
    for n in 2..=512u64 {
        for d in 1..=512u64 {
            let g = gcd_u64(d, n);
            let ind = d < 2 * g;
            assert_eq!(
                ind,
                n.is_multiple_of(d),
                "Threshold mismatch at N={n}, d={d}"
            );
            assert_eq!(
                gcd_u64(g, n),
                g,
                "Projection idempotence failed at N={n}, d={d}"
            );
            threshold_pairs += 1;
        }
    }

    let scales = [0.75_f64, 1.5_f64, 4.0_f64];
    let mut arc_checks = 0usize;
    let mut n77_leaks = [0usize; 3];
    let mut n77_max_heights = [0.0_f64; 3];
    for n in 2..=512u64 {
        let eta_star = 0.5 * (1.0 / (n as f64)).ln_1p();
        for (idx, &scale) in scales.iter().enumerate() {
            let eta = eta_star * scale;
            let peaks = arc_candidates(n, eta);
            let aliens: Vec<f64> = peaks
                .iter()
                .filter(|&&(m, _, _)| m != n)
                .map(|&(_, _, z)| z)
                .collect();
            assert_eq!(
                !aliens.is_empty(),
                scale > 1.0,
                "Alien threshold failed at N={n}, scale={scale}"
            );
            if n == 77 {
                n77_leaks[idx] = aliens.len();
                n77_max_heights[idx] = aliens.iter().copied().fold(0.0_f64, f64::max);
            }
            arc_checks += 1;
        }
    }

    let mut moment_max_err = 0.0_f64;
    for &(n, r, s) in &odd_semiprimes(5, 1000) {
        let eta = 0.75 * 0.5 * (1.0 / (n as f64)).ln_1p();
        let center = 0.5 * ((s as f64) / (r as f64)).ln();
        let mu2 = center * center + eta * eta / 6.0;
        let ln_n = (n as f64).ln();
        let recovered = 0.5 * ln_n * ln_n - 2.0 * mu2 + eta * eta / 3.0;
        let exact = 2.0 * (r as f64).ln() * (s as f64).ln();
        moment_max_err = moment_max_err.max((recovered - exact).abs());
    }
    assert!(
        moment_max_err < 1e-11,
        "Second-moment recovery error too large: {moment_max_err}"
    );

    SphereSummary {
        threshold_pairs,
        arc_checks,
        n77_leaks,
        n77_max_heights,
        moment_max_err,
    }
}

/// Pillar 2 summary: Gauss sums, orthogonal character channels, conics, and variance barrier.
#[derive(Debug, Clone, PartialEq)]
pub struct ChannelSummary {
    /// Number of odd moduli verified for `|G_N(k)|^2 / N = gcd(k, N)` (`3..=255`).
    pub odd_moduli_checked: usize,
    /// Total `(N, k)` Gauss-sum frequency pairs verified.
    pub gauss_pairs_checked: usize,
    /// Maximum absolute error of `|G_N(k)|^2 / N - gcd(k, N)`.
    pub gauss_max_err: f64,
    /// Number of distinct odd semiprimes (`5 <= p < q`, `pq <= 10000`) audited.
    pub semiprimes_checked: usize,
    /// Exact landmark values at `N = 77`: `(a, r, s, C_U(1), C_V(1), T(1), T(a), Var(Ξ))`.
    pub n77_record: (u64, u64, u64, i128, i128, i128, i128, i128),
}

/// Run Pillar 2 sweeps: Gauss-sum divisor kernel, orthogonal channels, lag-1, conics, and variance.
#[must_use]
pub fn run_channel_sweep() -> ChannelSummary {
    // Explicit even-modulus counterexample: N = 2, k = 1 -> G_2(1) = 1 + (-1) = 0 != gcd(1, 2) = 1.
    let g2_re = 1.0_f64 + (-TAU * 0.5).cos();
    let g2_im = (-TAU * 0.5).sin();
    assert!((g2_re * g2_re + g2_im * g2_im) < 1e-24);

    let mut odd_moduli_checked = 0usize;
    let mut gauss_pairs_checked = 0usize;
    let mut gauss_max_err = 0.0_f64;
    for n in (3..=255u64).step_by(2) {
        let nu = n as usize;
        let mut r1 = vec![0i64; nu];
        for t in 0..n {
            r1[((t * t) % n) as usize] += 1;
        }
        let cos_tbl: Vec<f64> = (0..nu)
            .map(|m| (TAU * (m as f64) / (n as f64)).cos())
            .collect();
        let sin_tbl: Vec<f64> = (0..nu)
            .map(|m| -(TAU * (m as f64) / (n as f64)).sin())
            .collect();
        for k in 0..nu {
            let mut re = 0.0_f64;
            let mut im = 0.0_f64;
            let mut idx = 0usize;
            for &cnt in &r1 {
                if cnt != 0 {
                    let cf = cnt as f64;
                    re += cf * cos_tbl[idx];
                    im += cf * sin_tbl[idx];
                }
                idx += k;
                if idx >= nu {
                    idx -= nu;
                }
            }
            let power = (re * re + im * im) / (n as f64);
            let exact = gcd_u64(k as u64, n) as f64;
            gauss_max_err = gauss_max_err.max((power - exact).abs());
            gauss_pairs_checked += 1;
        }
        odd_moduli_checked += 1;
    }
    assert!(
        gauss_max_err < 1e-9,
        "Gauss sum error too large: {gauss_max_err}"
    );

    let semis = odd_semiprimes(5, 10_000);
    assert_eq!(
        semis.len(),
        1464,
        "Expected 1464 odd semiprimes with p,q > 3 and pq <= 10000"
    );

    let mut n77_record = (0, 0, 0, 0, 0, 0, 0, 0);
    for &(n, p, q) in &semis {
        let nu = n as usize;
        let a = first_neg_jacobi(n);
        let mut r1 = vec![0i64; nu];
        let mut ra = vec![0i64; nu];
        for t in 0..n {
            let sq = (t * t) % n;
            r1[sq as usize] += 1;
            ra[((a * sq) % n) as usize] += 1;
        }
        let mut u = vec![0i64; nu];
        let mut v = vec![0i64; nu];
        let mut dot_uv: i128 = 0;
        for x in 0..nu {
            assert_eq!((r1[x] + ra[x]) % 2, 0);
            let jx = i64::from(jacobi(x as i128, n));
            u[x] = (r1[x] + ra[x]) / 2 - 1;
            v[x] = (r1[x] - ra[x]) / 2 - jx;
            dot_uv += i128::from(u[x]) * i128::from(v[x]);
        }
        assert_eq!(dot_uv, 0, "Channels not orthogonal at N={n}");

        let (r, s) = if jacobi(i128::from(a), p) == 1 {
            (p, q)
        } else {
            (q, p)
        };
        let mut cu1: i128 = 0;
        let mut cv1: i128 = 0;
        let mut cf1: i128 = 0;
        let mut t1: i128 = 0;
        let mut ta: i128 = 0;
        let mut var_num: i128 = 0;
        let n128 = i128::from(n);
        let s128 = i128::from(s);
        let r128 = i128::from(r);
        for x in 0..nu {
            let xn = if x + 1 == nu { 0 } else { x + 1 };
            let prod_u = i128::from(u[x]) * i128::from(u[xn]);
            cu1 += prod_u;
            cv1 += i128::from(v[x]) * i128::from(v[xn]);
            cf1 += i128::from(u[x] + v[x]) * i128::from(u[xn] + v[xn]);
            t1 += i128::from(r1[xn]) * i128::from(r1[x]);
            ta += i128::from(r1[xn]) * i128::from(ra[x]);
            let diff = -n128 * prod_u - s128;
            var_num += diff * diff;
        }
        assert_eq!(cu1, -s128);
        assert_eq!(cv1, -r128);
        assert_eq!(cf1, -(r128 + s128));
        assert_eq!(t1, (r128 - 1) * (s128 - 1));
        assert_eq!(ta, (r128 - 1) * (s128 + 1));
        assert_eq!(ta, n128 - 1 + r128 - s128);
        let expected_var = n128 * n128 - 2 * n128 * s128 - s128 * s128;
        assert_eq!(var_num, n128 * expected_var);

        if n == 77 {
            n77_record = (a, r, s, cu1, cv1, t1, ta, expected_var);
        }
    }

    ChannelSummary {
        odd_moduli_checked,
        gauss_pairs_checked,
        gauss_max_err,
        semiprimes_checked: semis.len(),
        n77_record,
    }
}

/// Pillar 3 summary: harmonic-pair 50% floor and cubic collision energy difference.
#[derive(Debug, Clone, PartialEq)]
pub struct HarmonicSummary {
    /// Semiprimes checked (`1464`).
    pub semiprimes_checked: usize,
    /// Number of semiprimes where the single fundamental harmonic `|\hat Z(s)|/(2s) < 0.5`.
    pub below_half_first: usize,
    /// Minimum of `max(|\hat Z(s)|, |\hat Z(2s)|)/(2s)` across all 1,464 semiprimes.
    pub global_min_pair: f64,
    /// Maximum public unit `c` needed across all 1,464 semiprimes.
    pub max_c: u64,
    /// Landmark `N = 8137` normalized harmonics `(first, second)`.
    pub n8137_harmonics: (f64, f64),
    /// Landmark `N = 77` cubic energy check `(E_2, E_1, Delta, decoded_r)`.
    pub n77_cubic: (i128, i128, i128, u64),
}

/// Compute exact cubic collision energy `E_c = #{(x, y) mod n : x^3 + c*x ≡ y^3 + c*y (mod n)}`.
#[must_use]
pub fn cubic_energy(n: u64, c: u64) -> i128 {
    let mut counts = vec![0i64; n as usize];
    for x in 0..n {
        let x2 = (x * x) % n;
        let x3 = (x2 * x) % n;
        let val = (x3 + (c * x) % n) % n;
        counts[val as usize] += 1;
    }
    counts
        .into_iter()
        .map(|v| i128::from(v) * i128::from(v))
        .sum()
}

/// Run Pillar 3 sweeps: `(l, 2l)` harmonic-pair floor and cubic collision-energy decoding.
#[must_use]
pub fn run_harmonic_sweep() -> HarmonicSummary {
    let semis = odd_semiprimes(5, 10_000);
    let mut below_half_first = 0usize;
    let mut global_min_pair = 1.0_f64;
    let mut max_c = 0u64;
    let mut n8137_harmonics = (0.0_f64, 0.0_f64);
    let mut n77_cubic = (0, 0, 0, 0);

    for &(n, p, q) in &semis {
        let c = first_neg_jacobi(n);
        max_c = max_c.max(c);
        let (r, s) = if jacobi(i128::from(c), p) == 1 {
            (p, q)
        } else {
            (q, p)
        };

        // Locate smallest positive support point u < r/2 directly from Z_c(x).
        let mut u = 0u64;
        for x in 1..=(r / 2) {
            let val = (x * x + n - (c % n)) % n;
            if gcd_u64(val, n) > 1 {
                u = x;
                break;
            }
        }
        assert!(u > 0 && 2 * u < r && (u * u) % r == c % r);

        // Exact DFT at k = s and k = 2s from Z_c, cross-checked against 2s * cos(2*pi*j*u/r).
        let mut re1 = 0.0_f64;
        let mut im1 = 0.0_f64;
        let mut re2 = 0.0_f64;
        let mut im2 = 0.0_f64;
        let mut support_count = 0u64;
        for x in 0..n {
            let val = (x * x + n - (c % n)) % n;
            if gcd_u64(val, n) > 1 {
                support_count += 1;
                let a1 = -TAU * (((s * x) % n) as f64) / (n as f64);
                let a2 = -TAU * (((2 * s * x) % n) as f64) / (n as f64);
                re1 += a1.cos();
                im1 += a1.sin();
                re2 += a2.cos();
                im2 += a2.sin();
            }
        }
        assert_eq!(support_count, 2 * s);
        let h1 = (re1 * re1 + im1 * im1).sqrt() / ((2 * s) as f64);
        let h2 = (re2 * re2 + im2 * im2).sqrt() / ((2 * s) as f64);
        let pred1 = (TAU * (u as f64) / (r as f64)).cos().abs();
        let pred2 = (2.0 * TAU * (u as f64) / (r as f64)).cos().abs();
        assert!((h1 - pred1).abs() < 1e-10);
        assert!((h2 - pred2).abs() < 1e-10);
        if h1 < 0.5 {
            below_half_first += 1;
        }
        let env = h1.max(h2);
        assert!(env >= 0.5 - 1e-12);
        global_min_pair = global_min_pair.min(env);
        if n == 8137 {
            n8137_harmonics = (h1, h2);
        }

        // Exact cubic collision-energy decoding without case splitting.
        let ec = cubic_energy(n, c);
        let e1 = cubic_energy(n, 1);
        let delta = ec - e1;
        assert_ne!(delta, 0);
        let lam_s = if delta > 0 { 1i128 } else { -1i128 };
        let j_neg3 = i128::from(jacobi(-3, n));
        let lam_r = j_neg3 * lam_s;
        let num = delta.abs() / 2 + 1 + 2 * lam_r;
        assert_eq!(num % 2, 0);
        let decoded_r = (num / 2) as u64;
        assert_eq!(decoded_r, r, "Cubic energy decode failed at N={n}");
        if n == 77 {
            n77_cubic = (ec, e1, delta, decoded_r);
        }
    }

    HarmonicSummary {
        semiprimes_checked: semis.len(),
        below_half_first,
        global_min_pair,
        max_c,
        n8137_harmonics,
        n77_cubic,
    }
}

/// Integer triangular wave `K_n(y) = n - 4 * min([y]_n, n - [y]_n)`.
#[must_use]
pub fn triangle_kernel(y: i128, n: u64) -> i128 {
    let n128 = i128::from(n);
    let rem = y.rem_euclid(n128);
    let dist = rem.min(n128 - rem);
    n128 - 4 * dist
}

/// Quadratic Bernoulli kernel `K_n^(2)(t) = 6*t^2 - 6*n*t + n^2`.
#[must_use]
pub fn quad_kernel(n: i128, t: i128) -> i128 {
    6 * t * t - 6 * n * t + n * n
}

/// Quartic Bernoulli kernel `K_n^(4)(t) = 30*t^2*(t - n)^2 - n^4`.
#[must_use]
pub fn quartic_kernel(n: i128, t: i128) -> i128 {
    let d = t - n;
    30 * t * t * d * d - n * n * n * n
}

/// Pillar 4 summary: two beacons on frequency one, folding law, Bernoulli kernels, moments,
/// coordinate-free idempotent, and smooth-order chains.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeaconsSummary {
    /// Number of semiprimes checked (`1464`).
    pub semiprimes_checked: usize,
    /// Total folding-law frequency equalities checked (`20496`).
    pub folding_checks: usize,
    /// Number of `S_2` Bernoulli checks recovering `s` (`1464`).
    pub s2_recoveries: usize,
    /// Number of `S_4` Bernoulli checks recovering `s` (`1446`, with 18 exceptions at `r = 5`).
    pub s4_recoveries: usize,
    /// Number of `r = 5` exceptions for `S_4` (`18`).
    pub s4_r5_exceptions: usize,
    /// Total even-moment `(N, m)` checks (`13176`).
    pub moment_checks: usize,
    /// Even character moments in the proved range `2*m < min(r, s) - 1` (`8660`).
    pub linear_in_range: usize,
    /// Exact mask-moment pole occurrences `m > 0, (s - 1) | 2*m` (`1542`).
    pub mask_poles: usize,
    /// Proxy `\tilde{P}` exact matches with full resultant (`5`) and nontrivial splits (`276`).
    pub proxy_exact_and_splits: (usize, usize),
    /// Landmark `N = 8137, c = 5` values `(u, v, A(1), A(2), S_2, W_res, D_res, e, full_res, proxy_res)`.
    pub n8137_beacons: (u64, u64, i128, i128, i128, u64, u64, u64, u64, u64),
    /// Verification counts for smooth-order chain exact `iff` across all 1,464 semiprimes at `B = 15`.
    pub smooth_iff_matches: usize,
}

/// Odd part and 2-adic valuation of positive integer `m`.
#[must_use]
pub fn split_two_adic(mut m: u64) -> (u32, u64) {
    assert!(m > 0);
    let v2 = m.trailing_zeros();
    m >>= v2;
    (v2, m)
}

/// Multiplicative order of `a` modulo prime `p` (assuming `p ∤ a`).
#[must_use]
pub fn mult_order_prime(a: u64, p: u64) -> u64 {
    let mut ord = p - 1;
    let mut d = 2u64;
    let mut rem = p - 1;
    while d * d <= rem {
        if rem.is_multiple_of(d) {
            while rem.is_multiple_of(d) {
                rem /= d;
            }
            while ord.is_multiple_of(d) && pow_mod(a, ord / d, p) == 1 {
                ord /= d;
            }
        }
        d += 1;
    }
    if rem > 1 && ord.is_multiple_of(rem) && pow_mod(a, ord / rem, p) == 1 {
        ord /= rem;
    }
    ord
}

/// Compute `base^(D_bound) mod m`, where `D_bound = lcm{n <= bound : n odd}`,
/// without overflowing `u64` by raising sequentially to each maximal odd prime power `<= bound`.
#[must_use]
pub fn pow_mod_odd_lcm(base: u64, bound: u64, m: u64) -> u64 {
    let mut acc = base % m;
    for p in sieve_primes(bound as usize) {
        if p == 2 {
            continue;
        }
        let mut pe = p;
        while pe <= bound / p {
            pe *= p;
        }
        acc = pow_mod(acc, pe, m);
    }
    acc
}

/// Binomial coefficient `C(n, k)` for small `n <= 20`.
#[must_use]
fn binom_u64(n: u64, k: u64) -> u64 {
    let k = k.min(n - k);
    let mut num: u128 = 1;
    for i in 0..k {
        num = num * u128::from(n - i) / u128::from(i + 1);
    }
    num as u64
}

/// Run Pillar 4 sweeps across all 1,464 odd semiprimes plus smooth-order necessity counterexamples.
#[must_use]
pub fn run_beacons_sweep() -> BeaconsSummary {
    let semis = odd_semiprimes(5, 10_000);
    let mut folding_checks = 0usize;
    let mut s2_recoveries = 0usize;
    let mut s4_recoveries = 0usize;
    let mut s4_r5_exceptions = 0usize;
    let mut moment_checks = 0usize;
    let mut linear_in_range = 0usize;
    let mut mask_poles = 0usize;
    let mut proxy_exact = 0usize;
    let mut proxy_splits = 0usize;
    let mut smooth_iff_matches = 0usize;
    let mut n8137_beacons = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0);

    let d15: u64 = 45_045; // lcm(1, 3, 5, 7, 9, 11, 13, 15)

    for &(n, p, q) in &semis {
        let c = first_neg_jacobi(n);
        let (r, s) = if jacobi(i128::from(c), p) == 1 {
            (p, q)
        } else {
            (q, p)
        };
        let n128 = i128::from(n);
        let r128 = i128::from(r);
        let s128 = i128::from(s);
        let c128 = i128::from(c);

        // Build support points of Z_c directly from N and c.
        let mut support = Vec::with_capacity((2 * s) as usize);
        let mut char_vals = vec![0i64; n as usize];
        for x in 0..n {
            let val = (i128::from(x) * i128::from(x) - c128).rem_euclid(n128);
            let jv = jacobi(val, n);
            char_vals[x as usize] = i64::from(jv);
            if jv == 0 {
                support.push(x);
            }
        }
        assert_eq!(support.len(), (2 * s) as usize);
        let u = support[0];
        let v = support[1];
        assert_eq!(u + v, r);
        assert!(2 * u < r && (u * u) % r == c % r);

        // Two-beacon frequency-1 and frequency-2 identities.
        let a1: i128 = support
            .iter()
            .map(|&x| triangle_kernel(i128::from(x), n))
            .sum();
        let a2: i128 = support
            .iter()
            .map(|&x| triangle_kernel(2 * i128::from(x), n))
            .sum();
        assert_eq!(a1, 2 * (i128::from(v) - 3 * i128::from(u)));
        assert_eq!(a1, 2 * (r128 - 4 * i128::from(u)));
        assert_eq!(a1.rem_euclid(4), 2);
        assert_eq!(a2, 2 * a1.abs() - 2 * r128);
        assert_eq!(gcd_i128_u64(a1 * a1 - 64 * c128, n), r);
        assert_eq!(a1.abs() - a2 / 2, r128);

        // Non-smallness bound: when r > 16*c, (|A(1)|/2)^2 >= r + 16*c.
        let d1 = a1.abs() / 2;
        if r > 16 * c {
            assert!(d1 * d1 >= r128 + 16 * c128);
        }

        // 14-frequency folding law grid (20,496 exact equalities).
        let ks = [
            0,
            1,
            2,
            3,
            4,
            5,
            r,
            s,
            2 * s,
            3 * s,
            n - 1,
            n,
            n + 1,
            (17 * n) / 31,
        ];
        for &k in &ks {
            let lhs: i128 = support
                .iter()
                .map(|&x| triangle_kernel(i128::from(k) * i128::from(x), n))
                .sum();
            let g = gcd_u64(k, s);
            let rhs = 2
                * i128::from(g)
                * i128::from(g)
                * triangle_kernel(i128::from(k / g) * i128::from(u), r);
            assert_eq!(lhs, rhs, "Folding mismatch at N={n}, k={k}");
            folding_checks += 1;
        }
        let a_s: i128 = support
            .iter()
            .map(|&x| triangle_kernel(i128::from(s) * i128::from(x), n))
            .sum();
        let a_2s: i128 = support
            .iter()
            .map(|&x| triangle_kernel(2 * i128::from(s) * i128::from(x), n))
            .sum();
        assert!(3 * a_s.abs().max(a_2s.abs()) >= 2 * s128 * n128);

        // Bernoulli polynomial kernels S_2 and S_4 (opposite branch s).
        let s2: i128 = support
            .iter()
            .map(|&x| quad_kernel(n128, i128::from(x)))
            .sum();
        let s4: i128 = support
            .iter()
            .map(|&x| quartic_kernel(n128, i128::from(x)))
            .sum();
        assert_eq!(s2, 2 * s128 * quad_kernel(r128, i128::from(u)));
        assert_eq!(s4, 2 * s128 * quartic_kernel(r128, i128::from(u)));
        assert_eq!(gcd_i128_u64(s2, n), s);
        s2_recoveries += 1;
        let g4 = gcd_i128_u64(s4, n);
        if r == 5 {
            assert_eq!(g4, n);
            s4_r5_exceptions += 1;
        } else {
            assert_eq!(g4, s);
            s4_recoveries += 1;
        }

        // Even moments m = 0..=8 (13,176 pairs).
        let inv4 = mod_inv(4, n).expect("4 invertible mod odd N");
        let c_over_4 = (u128::from(c % n) * u128::from(inv4) % u128::from(n)) as u64;
        let mut x2_pow = vec![1u64; n as usize];
        let x2_mod: Vec<u64> = (0..n).map(|x| (x * x) % n).collect();
        for m in 0..=8u64 {
            let mut lin_sum: i128 = 0;
            for x in 0..(n as usize) {
                lin_sum += i128::from(char_vals[x]) * i128::from(x2_pow[x]);
            }
            let lin_mod = lin_sum.rem_euclid(n128) as u64;
            let mask_sum: u64 = support
                .iter()
                .fold(0u64, |acc, &x| (acc + x2_pow[x as usize]) % n);

            let rule = (2 * u128::from(s) * u128::from(pow_mod(c, m, n)) % u128::from(n)) as u64;
            let pole = m > 0 && (2 * m).is_multiple_of(s - 1);
            if pole {
                mask_poles += 1;
                assert_ne!(mask_sum, rule);
                assert_eq!(
                    (i128::from(mask_sum) - i128::from(rule)).rem_euclid(r128),
                    0
                );
                assert_eq!(
                    (i128::from(mask_sum) - i128::from(rule)).rem_euclid(s128),
                    s128 - 2
                );
            } else {
                assert_eq!(mask_sum, rule);
            }
            if 2 * m < r.min(s) - 1 {
                linear_in_range += 1;
                let closed = (u128::from(binom_u64(2 * m, m)) * u128::from(pow_mod(c_over_4, m, n))
                    % u128::from(n)) as u64;
                assert_eq!(lin_mod, closed);
            }
            moment_checks += 1;
            for x in 0..(n as usize) {
                x2_pow[x] =
                    ((u128::from(x2_pow[x]) * u128::from(x2_mod[x])) % u128::from(n)) as u64;
            }
        }

        // Coordinate-free quadratic-ring idempotent vs X^N - X norm proxy.
        let half = (n - 1) / 2;
        let mut w_res: u64 = 1;
        for x in 1..=half {
            let term = (i128::from(c) - i128::from(x) * i128::from(x)).rem_euclid(n128) as u64;
            w_res = ((u128::from(w_res) * u128::from(term)) % u128::from(n)) as u64;
        }
        let d_res = ((u128::from(pow_mod(2, n, n)) * u128::from(pow_mod(c, half, n)))
            % u128::from(n)) as u64;
        let e = ((u128::from(w_res) * u128::from(mod_inv(d_res, n).expect("D_res invertible")))
            % u128::from(n)) as u64;
        assert_eq!(((u128::from(e) * u128::from(e)) % u128::from(n)) as u64, e);
        assert_eq!(e % r, 0);
        assert_eq!(e % s, 1);
        assert_eq!(gcd_u64(e, n), r);
        assert_eq!(gcd_u64(e + n - 1, n), s);

        let full_res = (i128::from(n)
            - (i128::from(c) * i128::from(w_res) * i128::from(w_res)).rem_euclid(n128))
        .rem_euclid(n128) as u64;
        let diff_c = (pow_mod(c, half, n) + n - 1) % n;
        let proxy_res = (i128::from(n)
            - (i128::from(c) * i128::from(diff_c) * i128::from(diff_c)).rem_euclid(n128))
        .rem_euclid(n128) as u64;
        if full_res == proxy_res {
            proxy_exact += 1;
        }
        let gd = gcd_u64(proxy_res, n);
        if gd > 1 && gd < n {
            proxy_splits += 1;
        }

        // Exact smooth-order chain iff check at B = 15.
        let (beta, _) = split_two_adic(s - 1);
        let (v2_or, odd_or) = split_two_adic(mult_order_prime(c, r));
        let (_, odd_os) = split_two_adic(mult_order_prime(c, s));
        let cond = d15.is_multiple_of(odd_or) && d15.is_multiple_of(odd_os) && v2_or < beta;
        let z_bm1 = pow_mod(c, d15 << (beta - 1), n);
        let inv2 = n.div_ceil(2);
        let cand_e = ((u128::from((n + 1 - z_bm1) % n) * u128::from(inv2)) % u128::from(n)) as u64;
        assert_eq!(cand_e == e, cond, "Smooth-chain iff mismatch at N={n}");
        smooth_iff_matches += 1;

        if n == 8137 {
            n8137_beacons = (u, v, a1, a2, s2, w_res, d_res, e, full_res, proxy_res);
            // Also verify the B = 52 smooth-order chain recovers e = 2370 directly.
            let mut z = pow_mod_odd_lcm(c, 52, n);
            let mut found_e = None;
            for _ in 0..14 {
                if (z * z) % n == 1 && z != 1 && z != n - 1 {
                    found_e = Some((((n + 1 - z) % n) * inv2) % n);
                    break;
                }
                z = (z * z) % n;
            }
            assert_eq!(found_e, Some(2370));
        }
    }

    // Verify both smooth-order necessity counterexamples at B = 3 (D_3 = 3).
    // 1) N = 221 = 17 * 13, c = 67: v_2(16)=4 > v_2(12)=2 yet z_1 = 67^6 gives e.
    assert_eq!(jacobi(67, 221), -1);
    let z_221 = pow_mod(67, 3 << 1, 221);
    let e_221 = (((221 + 1 - z_221) % 221) * 111) % 221;
    assert_eq!(e_221 % 17, 0);
    assert_eq!(e_221 % 13, 1);
    // 2) N = 589 = 31 * 19, c = 160: odd(30)=15 ∤ 3 and odd(18)=9 ∤ 3 yet z_0 = 160^3 gives e.
    assert_eq!(jacobi(160, 589), -1);
    let z_589 = pow_mod(160, 3, 589);
    let e_589 = (((589 + 1 - z_589) % 589) * 295) % 589;
    assert_eq!(e_589 % 31, 0);
    assert_eq!(e_589 % 19, 1);

    BeaconsSummary {
        semiprimes_checked: semis.len(),
        folding_checks,
        s2_recoveries,
        s4_recoveries,
        s4_r5_exceptions,
        moment_checks,
        linear_in_range,
        mask_poles,
        proxy_exact_and_splits: (proxy_exact, proxy_splits),
        n8137_beacons,
        smooth_iff_matches,
    }
}

/// Factor `n >= 1` into prime factors in nonincreasing order.
#[must_use]
pub fn prime_factors_desc(mut n: u64) -> Vec<u64> {
    let mut factors = Vec::new();
    let mut d = 2u64;
    while d * d <= n {
        while n.is_multiple_of(d) {
            factors.push(d);
            n /= d;
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        factors.push(n);
    }
    factors.reverse();
    factors
}

/// Optimal multiplicative route cost `M(n)` along the unique nonincreasing-prime chain.
#[must_use]
pub fn optimal_route_cost(n: u64) -> u128 {
    assert!(n >= 1);
    let mut cur = u128::from(n);
    let mut acc: u128 = 1;
    for p in prime_factors_desc(n) {
        acc = acc.checked_mul(cur).expect("M(n) overflow in u128");
        cur /= u128::from(p);
    }
    assert_eq!(cur, 1);
    acc
}

/// Exact integer `k`-th root of a perfect `k`-th power `val` via binary search.
#[must_use]
pub fn exact_integer_root(val: u64, k: u32) -> u64 {
    assert!(k >= 1);
    if k == 1 || val <= 1 {
        return val;
    }
    let mut lo = 1u64;
    let mut hi = val;
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        let pow = u128::from(mid).checked_pow(k).unwrap_or(u128::MAX);
        match pow.cmp(&u128::from(val)) {
            std::cmp::Ordering::Equal => return mid,
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid - 1,
        }
    }
    panic!("Expected exact {k}-th power for {val}");
}

/// Divisor-free polynomial-time decoder `unpack(n, M(n)^2)` returning `[(p^mu, mu), ...]`.
#[must_use]
pub fn unpack_route(mut n: u64, mut q_sq: u128) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    while n > 1 {
        let n128 = u128::from(n);
        let mut j = 0u32;
        let mut q_rem = q_sq;
        while q_rem.is_multiple_of(n128) {
            q_rem /= n128;
            j += 1;
        }
        assert!(j >= 2, "Invalid optimal square for N={n}");
        let d = gcd_u128(n128, q_rem) as u64;
        let d128 = u128::from(d);
        let block = n / d;
        out.push((block, j - 1));
        let d_pow = d128.checked_pow(j - 2).expect("d^(j-2) overflow");
        assert!(q_rem.is_multiple_of(d_pow));
        q_sq = q_rem / d_pow;
        n = d;
    }
    out
}

/// Exact 1-bit optimal toll predicate `Hit(n, tau)`: `true` iff `n / p_max(n) <= tau`.
#[must_use]
pub fn optimal_toll_hit(n: u64, tau: u64) -> bool {
    assert!(n > 1 && tau >= 1 && tau < n);
    let p_max = prime_factors_desc(n)[0];
    n / p_max <= tau
}

/// Pillar 5 summary: optimal route cost `M(N)`, divisor-free `unpack`, and 1-bit toll sweep.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouteSummary {
    /// Total integers `1..=2000` verified via `unpack(N, M(N)^2)`.
    pub unpack_checked: usize,
    /// Total `(N, tau)` 1-bit toll transitions verified (`2 <= N <= 200`, `1 <= tau < N`).
    pub toll_checks: usize,
    /// Landmark `M(539)` (`184877`) and decoded blocks `[(11, 1), (49, 2)]`.
    pub n539_cost: u128,
    /// Landmark `M(847)` (`456533`) and decoded blocks `[(121, 2), (7, 1)]`.
    pub n847_cost: u128,
}

/// Run Pillar 5 sweeps across `1..=2000` for `unpack` and `2..=200` for 1-bit tolls.
#[must_use]
pub fn run_route_sweep() -> RouteSummary {
    let mut unpack_checked = 0usize;
    for n in 1..=2000u64 {
        let m_cost = optimal_route_cost(n);
        let q_sq = m_cost.checked_mul(m_cost).expect("M(n)^2 overflow in u128");
        let blocks = unpack_route(n, q_sq);
        // Reconstruct prime list from decoded blocks via exact integer roots.
        let mut rebuilt = Vec::new();
        let mut prod = 1u64;
        for &(blk, mu) in &blocks {
            let p = exact_integer_root(blk, mu);
            for _ in 0..mu {
                rebuilt.push(p);
                prod *= p;
            }
        }
        assert_eq!(prod, n);
        assert_eq!(rebuilt, prime_factors_desc(n), "unpack mismatch at N={n}");
        unpack_checked += 1;
    }

    let mut toll_checks = 0usize;
    for n in 2..=200u64 {
        let factors = prime_factors_desc(n);
        let p_max = factors[0];
        let cutoff = n / p_max;
        for tau in 1..n {
            // Direct toll along optimal chain: state 0 is n > tau (toll 1), state 1 is n/p_max.
            let opt_toll = {
                let mut cur = n;
                let mut t = 0u64;
                for &p in &factors {
                    if cur > tau {
                        t += 1;
                    }
                    cur /= p;
                }
                t
            };
            let hit = opt_toll <= 1;
            assert_eq!(hit, cutoff <= tau);
            assert_eq!(hit, optimal_toll_hit(n, tau));
            toll_checks += 1;
        }
    }
    assert!(!optimal_toll_hit(539, 48));
    assert!(optimal_toll_hit(539, 49));

    RouteSummary {
        unpack_checked,
        toll_checks,
        n539_cost: optimal_route_cost(539),
        n847_cost: optimal_route_cost(847),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pillar1_divisor_sphere_and_arc_threshold() {
        let s = run_sphere_sweep();
        assert_eq!(s.threshold_pairs, 511 * 512);
        assert_eq!(s.arc_checks, 511 * 3);
        assert_eq!(s.n77_leaks, [0, 14, 41]);
        assert!((s.n77_max_heights[0] - 0.0).abs() < 1e-12);
        assert!((s.n77_max_heights[1] - 1.0 / 3.0).abs() < 1e-12);
        assert!((s.n77_max_heights[2] - 0.75).abs() < 1e-12);
    }

    #[test]
    fn pillar2_orthogonal_channels_and_variance() {
        let c = run_channel_sweep();
        assert_eq!(c.odd_moduli_checked, 127);
        assert_eq!(c.semiprimes_checked, 1464);
        assert_eq!(c.n77_record, (2, 7, 11, -11, -7, 60, 72, 4114));
    }

    #[test]
    fn pillar3_harmonic_pair_and_cubic_energy() {
        let h = run_harmonic_sweep();
        assert_eq!(h.semiprimes_checked, 1464);
        assert_eq!(h.below_half_first, 528);
        assert!((h.global_min_pair - 0.5072).abs() < 1e-3);
        assert!(h.max_c <= 23);
        assert!((h.n8137_harmonics.0 - 0.01988).abs() < 1e-4);
        assert!((h.n8137_harmonics.1 - 0.99921).abs() < 1e-4);
        assert_eq!(h.n77_cubic, (231, 253, -22, 7));
    }

    #[test]
    fn pillar4_two_beacons_bernoulli_idempotent_and_chains() {
        let b = run_beacons_sweep();
        assert_eq!(b.semiprimes_checked, 1464);
        assert_eq!(b.folding_checks, 20_496);
        assert_eq!(b.s2_recoveries, 1464);
        assert_eq!(b.s4_recoveries, 1446);
        assert_eq!(b.s4_r5_exceptions, 18);
        assert_eq!(b.moment_checks, 13_176);
        assert_eq!(b.linear_in_range, 8_660);
        assert_eq!(b.mask_poles, 1_542);
        assert_eq!(b.proxy_exact_and_splits, (5, 276));
        assert_eq!(
            b.n8137_beacons,
            (20, 59, -2, -154, -172_834, 1501, 677, 2370, 4740, 7851)
        );
        assert_eq!(b.smooth_iff_matches, 1464);
    }

    #[test]
    fn pillar5_optimal_route_unpack_and_toll() {
        let r = run_route_sweep();
        assert_eq!(r.unpack_checked, 2000);
        assert_eq!(r.n539_cost, 184_877);
        assert_eq!(r.n847_cost, 456_533);
        assert_eq!(
            unpack_route(539, 184_877u128 * 184_877),
            vec![(11, 1), (49, 2)]
        );
        assert_eq!(
            unpack_route(847, 456_533u128 * 456_533),
            vec![(121, 2), (7, 1)]
        );
        assert_eq!(unpack_route(49, 343u128 * 343), vec![(49, 2)]);
        assert_eq!(unpack_route(1, 1), vec![]);
    }
}
