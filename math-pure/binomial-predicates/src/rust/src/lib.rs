//! Exact integer controls for safe-window binomial threshold predicates,
//! boundary collapse at `k = 2 * min_fac(n)`, doubling-minus-one factoring,
//! and known-support Walsh--Hadamard recovery.

/// Greatest common divisor via the Euclidean algorithm.
pub fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Modular inverse of `a` modulo `m`, assuming `gcd(a, m) == 1` and `m >= 2`.
pub fn mod_inv(a: u128, m: u128) -> u128 {
    let (mut t, mut new_t): (i128, i128) = (0, 1);
    let (mut r, mut new_r): (i128, i128) = (m as i128, (a % m) as i128);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    assert_eq!(r, 1, "modular inverse requires coprime inputs");
    if t < 0 {
        (t + m as i128) as u128
    } else {
        t as u128
    }
}

/// Modular exponentiation `base^exp mod modulus`.
pub fn mod_pow(mut base: u128, mut exp: u128, modulus: u128) -> u128 {
    if modulus == 1 {
        return 0;
    }
    let mut acc = 1_u128;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % modulus;
        }
        base = (base * base) % modulus;
        exp >>= 1;
    }
    acc
}

/// Smallest prime factor of `n` (returning `1` for `n <= 1`).
pub fn min_fac(n: u64) -> u64 {
    if n <= 1 {
        return 1;
    }
    if n.is_multiple_of(2) {
        return 2;
    }
    let mut d = 3_u64;
    while d * d <= n {
        if n.is_multiple_of(d) {
            return d;
        }
        d += 2;
    }
    n
}

/// Bit length `floor(log2(n)) + 1` for `n >= 1`, and `0` for `n == 0`.
pub fn bit_len(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        u64::from(u64::BITS - n.leading_zeros())
    }
}

/// Prime-power factorization of `n >= 1` as `(prime, exponent)` pairs.
pub fn factor_prime_powers(mut n: u64) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut d = 2_u64;
    while d * d <= n {
        if n.is_multiple_of(d) {
            let mut e = 0_u32;
            while n.is_multiple_of(d) {
                n /= d;
                e += 1;
            }
            out.push((d, e));
        }
        d = if d == 2 { 3 } else { d + 2 };
    }
    if n > 1 {
        out.push((n, 1));
    }
    out
}

/// Compute `binom(n + k, k) mod q^e` exactly using prime-power valuation stripping.
fn binom_mod_prime_power(n: u64, k: u64, q: u64, e: u32) -> u128 {
    let mod_qe = (q as u128).pow(e);
    let q128 = q as u128;
    let mut val = 0_i64;
    let mut num = 1_u128;
    let mut den = 1_u128;
    for j in 1..=k {
        let mut a = (n + j) as u128;
        while a.is_multiple_of(q128) {
            a /= q128;
            val += 1;
        }
        num = (num * (a % mod_qe)) % mod_qe;

        let mut b = j as u128;
        while b.is_multiple_of(q128) {
            b /= q128;
            val -= 1;
        }
        den = (den * (b % mod_qe)) % mod_qe;
    }
    assert!(val >= 0, "binomial coefficient is an integer");
    let v = val as u32;
    if v >= e {
        return 0;
    }
    let inv_den = mod_inv(den, mod_qe);
    let unit_part = (num * inv_den) % mod_qe;
    (unit_part * q128.pow(v)) % mod_qe
}

/// Exact residue `C(n, k) = binom(n + k, k) mod n` for `n >= 2` via CRT over prime powers.
pub fn binom_probe_mod(n: u64, k: u64) -> u64 {
    assert!(n >= 2, "modulus must be at least 2");
    let n128 = n as u128;
    let mut acc = 0_u128;
    for (q, e) in factor_prime_powers(n) {
        let m_i = (q as u128).pow(e);
        let r_i = binom_mod_prime_power(n, k, q, e);
        let other = n128 / m_i;
        let inv_other = mod_inv(other, m_i);
        acc = (acc + r_i * other % n128 * inv_other) % n128;
    }
    acc as u64
}

/// Dual-number jet state tracking `k! mod n^2` and `jet_tangent(k) mod n`.
#[derive(Debug, Clone, Copy)]
pub struct JetState {
    n: u128,
    a: u128,
    b: u128,
}

impl JetState {
    /// Initialize the jet at `k = 0` for modulus `n >= 2`.
    pub fn new(n: u64) -> Self {
        assert!(n >= 2, "modulus must be at least 2");
        Self {
            n: n as u128,
            a: 1,
            b: 0,
        }
    }

    /// Advance the jet from `k - 1` to `k >= 1`.
    pub fn step(&mut self, k: u64) {
        let j = k as u128;
        let n2 = self.n * self.n;
        self.b = (j * self.b + self.a) % self.n;
        self.a = (j * self.a) % n2;
    }

    /// Greatest common divisor `gcd(n, k!)`.
    pub fn factor_gcd(&self) -> u64 {
        gcd(self.n, self.a) as u64
    }

    /// Decode `C(n, k) mod n` uniquely on the safe window `k < 2 * min_fac(n)`.
    pub fn decode(&self) -> u64 {
        let g = gcd(self.n, self.a);
        let unit = (self.a / g) % self.n;
        let inv_unit = mod_inv(unit, self.n);
        let mass = ((self.n / g) * self.b % self.n) * inv_unit % self.n;
        ((1 + mass) % self.n) as u64
    }
}

/// Arithmetic characterization of boundary collapse `C(n, 2p) ≡ 1 (mod n)` for all `n >= 2`.
pub fn boundary_collapse_theorem(n: u64) -> bool {
    assert!(n >= 2, "n must be at least 2");
    if n.is_multiple_of(2) {
        return n % 24 == 2 || n % 24 == 10;
    }
    let p = min_fac(n);
    for (q, _) in factor_prime_powers(n) {
        if q > p && q < 2 * p {
            return false;
        }
    }
    (n / p + 3).is_multiple_of(p)
}

/// Trace metrics collected during safe-window factorization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactorTrace {
    /// Prime factors in non-decreasing order.
    pub factors: Vec<u64>,
    /// Total number of one-bit queries issued.
    pub queries: u64,
    /// Sum of queried thresholds `k` (direct tariff).
    pub direct_bill: u64,
    /// Maximum queried threshold `k`.
    pub peak_k: u64,
}

fn safe_sensor(n: u64, k: u64) -> bool {
    let p = min_fac(n);
    assert!(k < 2 * p, "query k={k} exited safe window 2*p={}", 2 * p);
    let mut fac_mod = 1_u128;
    let n128 = n as u128;
    for i in 1..=k {
        fac_mod = (fac_mod * i as u128) % n128;
    }
    gcd(n128, fac_mod) > 1
}

/// Locate the smallest prime factor of `n >= 2` using the sharp doubling-minus-one schedule.
pub fn locate_sharp(n: u64, queries: &mut u64, bill: &mut u64, peak: &mut u64) -> u64 {
    assert!(n >= 2);
    let mut t = 1_u32;
    loop {
        let k = (1_u64 << (t + 1)) - 1;
        *queries += 1;
        *bill += k;
        *peak = (*peak).max(k);
        if safe_sensor(n, k) {
            break;
        }
        t += 1;
    }
    let mut lo = 1_u64 << t;
    let mut hi = (1_u64 << (t + 1)) - 1;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        *queries += 1;
        *bill += mid;
        *peak = (*peak).max(mid);
        if safe_sensor(n, mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// Complete factorization of `n >= 1` using `locate_sharp` (at most `2*(b(n)-1)` queries).
pub fn factor_sharp(n: u64) -> FactorTrace {
    assert!(n >= 1);
    let mut cur = n;
    let mut factors = Vec::new();
    let (mut queries, mut direct_bill, mut peak_k) = (0, 0, 0);
    while cur >= 2 {
        let p = locate_sharp(cur, &mut queries, &mut direct_bill, &mut peak_k);
        assert_eq!(p, min_fac(cur));
        factors.push(p);
        cur /= p;
    }
    assert!(queries <= 2 * (bit_len(n) - 1));
    FactorTrace {
        factors,
        queries,
        direct_bill,
        peak_k,
    }
}

/// Baseline doubling-power factorization of `n >= 1` (at most `3*(b(n)-1)` queries).
pub fn factor_baseline(n: u64) -> FactorTrace {
    assert!(n >= 1);
    let mut cur = n;
    let mut factors = Vec::new();
    let (mut queries, mut direct_bill, mut peak_k) = (0, 0, 0);
    while cur >= 2 {
        let mut a = 1_u64;
        loop {
            let k = 2 * a;
            queries += 1;
            direct_bill += k;
            peak_k = peak_k.max(k);
            if safe_sensor(cur, k) {
                break;
            }
            a = k;
        }
        let mut step = a / 2;
        while step > 0 {
            let k = a + step;
            queries += 1;
            direct_bill += k;
            peak_k = peak_k.max(k);
            if !safe_sensor(cur, k) {
                a = k;
            }
            step /= 2;
        }
        let p = a + 1;
        assert_eq!(p, min_fac(cur));
        factors.push(p);
        cur /= p;
    }
    assert!(queries <= 3 * (bit_len(n) - 1));
    FactorTrace {
        factors,
        queries,
        direct_bill,
        peak_k,
    }
}

/// Summary statistics over an exhaustive sweep `1..=limit`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SweepSummary {
    /// Upper bound `limit` of the sweep.
    pub limit: u64,
    /// Total safe-window probes checked across `2..=limit`.
    pub safe_probes: u64,
    /// Maximum `factor_sharp` query count observed.
    pub max_sharp_queries: u64,
    /// Maximum `factor_baseline` query count observed.
    pub max_baseline_queries: u64,
    /// Sum of `factor_sharp` queries over `1..=limit`.
    pub total_sharp_queries: u64,
    /// Sum of `factor_baseline` queries over `1..=limit`.
    pub total_baseline_queries: u64,
    /// Number of composite `n` in `2..=limit` whose boundary `k = 2p` collapses (`C(n,2p) ≡ 1`).
    pub composite_collapses: u64,
    /// Number of even composite collapses (`n ≡ 2, 10 mod 24`, `n >= 10`).
    pub even_composite_collapses: u64,
    /// Number of odd composite collapses (`p | (n/p + 3)` and no prime divisor in `(p, 2p)`).
    pub odd_composite_collapses: u64,
}

/// Run the full verification sweep on `1..=limit`.
pub fn sweep_exact(limit: u64) -> SweepSummary {
    let mut safe_probes = 0_u64;
    let mut max_sharp_queries = 0_u64;
    let mut max_baseline_queries = 0_u64;
    let mut total_sharp_queries = 0_u64;
    let mut total_baseline_queries = 0_u64;
    let mut composite_collapses = 0_u64;
    let mut even_composite_collapses = 0_u64;
    let mut odd_composite_collapses = 0_u64;

    for n in 1..=limit {
        let sharp = factor_sharp(n);
        let base = factor_baseline(n);
        assert_eq!(sharp.factors, base.factors);
        max_sharp_queries = max_sharp_queries.max(sharp.queries);
        max_baseline_queries = max_baseline_queries.max(base.queries);
        total_sharp_queries += sharp.queries;
        total_baseline_queries += base.queries;

        if n < 2 {
            continue;
        }
        let p = min_fac(n);
        let mut jet = JetState::new(n);
        let mut mass = 0_u64;
        for k in 0..(2 * p) {
            if k > 0 {
                jet.step(k);
            }
            if k >= 2 && n.is_multiple_of(k) {
                mass += n / k;
            }
            assert!(mass < n);
            let res = jet.decode();
            assert_eq!(res, (1 + mass) % n);
            assert_eq!(res != 1, k >= p);
            assert_eq!(jet.factor_gcd() > 1, k >= p);
            if n <= 512 || (n != p && (k == 0 || k == p - 1 || k == p || k == 2 * p - 1)) {
                assert_eq!(binom_probe_mod(n, k), res);
            }
            safe_probes += 1;
        }
        if n != p {
            let bdry = binom_probe_mod(n, 2 * p);
            let pred = boundary_collapse_theorem(n);
            assert_eq!(bdry == 1, pred, "boundary mismatch at n={n}");
            if pred {
                composite_collapses += 1;
                if n.is_multiple_of(2) {
                    even_composite_collapses += 1;
                } else {
                    odd_composite_collapses += 1;
                }
            }
        }
    }

    SweepSummary {
        limit,
        safe_probes,
        max_sharp_queries,
        max_baseline_queries,
        total_sharp_queries,
        total_baseline_queries,
        composite_collapses,
        even_composite_collapses,
        odd_composite_collapses,
    }
}

/// Gaussian elimination over `F_2` on bit-packed rows of width `width`.
fn f2_row_reduce(mut rows: Vec<u32>, width: usize) -> (Vec<u32>, usize) {
    let mut rank = 0;
    for col in 0..width {
        let Some(piv) = (rank..rows.len()).find(|&r| ((rows[r] >> col) & 1) == 1) else {
            continue;
        };
        rows.swap(rank, piv);
        for r in 0..rows.len() {
            if r != rank && ((rows[r] >> col) & 1) == 1 {
                rows[r] ^= rows[rank];
            }
        }
        rank += 1;
    }
    (rows, rank)
}

/// Calibrate `s` primes `p ≡ 1 (mod max(8, 2^(K+1)))` realizing an invertible fourth-power sign matrix.
pub fn walsh_calibrate(support: &[u64], k_bits: u32) -> (Vec<u64>, Vec<u32>, u64) {
    let s = support.len();
    let step = (1_u64 << (k_bits + 1)).max(8);
    let mut primes = Vec::with_capacity(s);
    let mut rows = Vec::with_capacity(s);
    let mut checked = 0_u64;
    let mut p = 1 + step;
    while rows.len() < s {
        if min_fac(p) == p && !support.contains(&p) {
            checked += 1;
            let exp = (p - 1) / 4;
            let mut row = 0_u32;
            let mut ok = true;
            for (j, &r) in support.iter().enumerate() {
                let y = mod_pow(r as u128, exp as u128, p as u128);
                if y == 1 {
                    // bit 0
                } else if y == (p - 1) as u128 {
                    row |= 1 << j;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                let mut cand = rows.clone();
                cand.push(row);
                let (_, rank) = f2_row_reduce(cand, s);
                if rank == rows.len() + 1 {
                    primes.push(p);
                    rows.push(row);
                }
            }
        }
        p += step;
    }
    (primes, rows, checked)
}

/// Evaluate the exact `m`-th power character bit `0` (residue) or `1` (non-residue) of
/// `∏ support[j]^delta[j]` modulo `p`.
fn power_bit(support: &[u64], delta: &[i32], p: u64, m: u64) -> u32 {
    let p128 = p as u128;
    let mut u = 1_u128;
    for (&r, &e) in support.iter().zip(delta.iter()) {
        if e >= 0 {
            u = (u * mod_pow(r as u128, e as u128, p128)) % p128;
        } else {
            let inv = mod_inv(r as u128, p128);
            u = (u * mod_pow(inv, (-e) as u128, p128)) % p128;
        }
    }
    let sym = mod_pow(u, ((p - 1) / m) as u128, p128);
    if sym == 1 { 0 } else { 1 }
}

/// Exhaustively verify exact `s * K`-bit Walsh--Hadamard recovery on `S = [2, 5, 7], K = 3`.
/// Returns `(primes, checked, recovered_count, distinct_words, trace_20_7)`.
pub fn verify_walsh_512() -> ([u64; 3], u64, usize, usize, [i32; 3]) {
    let support = [2_u64, 5, 7];
    let k_bits = 3_u32;
    let (primes, rows, checked) = walsh_calibrate(&support, k_bits);
    let mut seen_words = std::collections::BTreeSet::new();
    let mut recovered_count = 0_usize;

    let decode_one = |target: [i32; 3]| -> ([i32; 3], u32) {
        let mut acc = [0_i32; 3];
        let mut codeword = 0_u32;
        for k in 0..k_bits {
            let m = 1_u64 << (k + 2);
            let delta = [target[0] - acc[0], target[1] - acc[1], target[2] - acc[2]];
            let mut aug = Vec::with_capacity(3);
            for (idx, (&p, &row)) in primes.iter().zip(rows.iter()).enumerate() {
                let bit = power_bit(&support, &delta, p, m);
                codeword |= bit << (3 * k + idx as u32);
                aug.push(row | (bit << 3));
            }
            let (red, rank) = f2_row_reduce(aug, 3);
            assert_eq!(rank, 3);
            for j in 0..3 {
                let bit = ((red[j] >> 3) & 1) as i32;
                acc[j] += bit << k;
            }
        }
        let signed = [
            if acc[0] >= 4 { acc[0] - 8 } else { acc[0] },
            if acc[1] >= 4 { acc[1] - 8 } else { acc[1] },
            if acc[2] >= 4 { acc[2] - 8 } else { acc[2] },
        ];
        (signed, codeword)
    };

    for e0 in -4..4 {
        for e1 in -4..4 {
            for e2 in -4..4 {
                let target = [e0, e1, e2];
                let (got, word) = decode_one(target);
                assert_eq!(got, target);
                seen_words.insert(word);
                recovered_count += 1;
            }
        }
    }
    let (got_20_7, _) = decode_one([2, 1, -1]);
    assert_eq!(got_20_7, [2, 1, -1]);
    (
        [primes[0], primes[1], primes[2]],
        checked,
        recovered_count,
        seen_words.len(),
        got_20_7,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn landmark_boundary_cases() {
        assert_eq!(binom_probe_mod(9, 6), 1);
        assert!(boundary_collapse_theorem(9));
        assert_eq!(binom_probe_mod(10, 4), 1);
        assert!(boundary_collapse_theorem(10));
        assert_eq!(binom_probe_mod(14, 4), 8);
        assert!(!boundary_collapse_theorem(14));
        assert_eq!(binom_probe_mod(35, 10), 6);
        assert!(!boundary_collapse_theorem(35));
        assert_eq!(binom_probe_mod(85, 10), 1);
        assert!(boundary_collapse_theorem(85));
    }

    #[test]
    fn sharp_factor_landmarks() {
        let f35 = factor_sharp(35);
        assert_eq!(f35.factors, vec![5, 7]);
        assert!(f35.queries <= 2 * (bit_len(35) - 1));
        let f12 = factor_sharp(12);
        assert_eq!(f12.factors, vec![2, 2, 3]);
        assert_eq!(f12.queries, 6);
        let f4096 = factor_sharp(4096);
        assert_eq!(f4096.factors, vec![2; 12]);
        assert_eq!(f4096.queries, 24);
    }

    #[test]
    fn walsh_all_512() {
        let (primes, _, count, words, w20_7) = verify_walsh_512();
        assert_eq!(primes.len(), 3);
        assert_eq!(count, 512);
        assert_eq!(words, 512);
        assert_eq!(w20_7, [2, 1, -1]);
    }

    #[test]
    fn small_sweep_exact() {
        let s = sweep_exact(300);
        assert_eq!(s.limit, 300);
        assert!(s.composite_collapses > 0);
        assert!(s.max_sharp_queries <= 16);
    }
}
