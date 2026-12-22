//! Uniform-copy controls for the list experiment.
//! Repetition is implicit in the parent index. No product array is constructed.

use std::f64::consts::PI;

/// Sum with a carried compensation, including the low part of each product.
fn dot(a: &[f64], q: usize) -> f64 {
    let (mut sum, mut tail) = (0.0_f64, 0.0_f64);
    for (i, &x) in a.iter().enumerate() {
        let y = a[i / q];
        let v = x * y;
        let t = sum + v;
        tail += if sum >= v {
            (sum - t) + v
        } else {
            (v - t) + sum
        };
        tail += x.mul_add(y, -v);
        sum = t;
    }
    (sum + tail) / (q as f64).sqrt()
}

/// Generate one normalized profile. Methods 0 to 3 are flat, harmonic,
/// unshifted sine and shifted sine respectively.
///
/// # Errors
/// Reject a size outside the comparison range, unknown family or zero norm.
pub fn profile(n: usize, method: u8) -> Result<Vec<f64>, &'static str> {
    if !(2..=1 << 22).contains(&n) || method > 3 {
        return Err("unsupported size or profile");
    }
    let mut values = Vec::with_capacity(n);
    let offset = if method == 3 { 2.0 } else { 0.0 };
    let span = (n as f64).ln() + offset;
    for index in 1..=n {
        let x = index as f64;
        let mut v = if method == 0 { 1.0 } else { 1.0 / x.sqrt() };
        if method >= 2 {
            v *= if index == n {
                0.0
            } else {
                (PI * (x.ln() + offset) / span).sin()
            };
        }
        values.push(v);
    }
    let norm = dot(&values, 1).sqrt();
    if !norm.is_finite() || norm <= 0.0 {
        return Err("invalid profile norm");
    }
    for x in &mut values {
        *x /= norm;
    }
    Ok(values)
}

/// Evaluate the six uniform targets for one profile, before and after sorting.
///
/// # Errors
/// Reject an invalid profile or violation of the ordering and unit norm checks.
pub fn compare(k: u32, method: u8) -> Result<String, &'static str> {
    use std::fmt::Write;
    if !(2..=22).contains(&k) {
        return Err("exponent outside 2 to 22");
    }
    let n = 1_usize << k;
    let a = profile(n, method)?;
    let mut b = a.clone();
    if method >= 2 {
        b.sort_unstable_by(|x, y| y.total_cmp(x));
    }
    let mut rows = String::with_capacity(1024);
    for q in [2, 3, 4, 5, 7, 10] {
        let raw = dot(&a, q);
        let best = dot(&b, q);
        if !best.is_finite() || !raw.is_finite() || best + 1e-11 < raw || best > 1.0 || raw < 0.0 {
            return Err("ordering or overlap invariant failed");
        }
        let distance = (2.0 - 2.0 * best).sqrt();
        let bound = best.acos() / (2.0 * PI);
        let scaled = distance * (n as f64).ln() / (PI * (q as f64).ln());
        writeln!(rows,"{k},{n},{method},{q},{:.16},{raw:.16},{best:.16},{distance:.16},{bound:.16},{scaled:.16}",b[0])
            .map_err(|_|"failed to format measurements")?;
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::{compare, dot, profile};
    #[test]
    fn invalid_data() {
        for (n, m) in [(0, 0), (1, 2), (2, 2), (7, 4), (4_194_305, 1)] {
            assert!(profile(n, m).is_err());
        }
        assert!(compare(23, 0).is_err());
        assert!(compare(1, 3).is_err());
    }
    #[test]
    fn flat_and_point() -> Result<(), &'static str> {
        for a in [profile(32, 0)?, profile(2, 3)?] {
            assert!((dot(&a, 1) - 1.0).abs() < 5e-15);
            assert!((dot(&a, 2) - 0.5_f64.sqrt()).abs() < 5e-15);
        }
        Ok(())
    }
    #[test]
    fn sorting_gain() -> Result<(), &'static str> {
        let mut a = profile(32, 2)?;
        let before = dot(&a, 3);
        a.sort_unstable_by(|x, y| y.total_cmp(x));
        assert!(dot(&a, 3) > before);
        for m in 0..=3 {
            assert_eq!(compare(5, m)?.lines().count(), 6);
        }
        Ok(())
    }
}
