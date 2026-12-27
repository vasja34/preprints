//! Independent controls. The finite grid uses an integer cubic, without a matrix inverse.
//! The spectral check works on the pairing matrix itself, without forming its inverse.

pub const STEPS: usize = 36;

/// Numerators are over 2^j. Bounds keep every cubic product in i128 range.
/// F means a failed positivity test. R and L are the retained halves otherwise.
pub fn trace(y: [i32; 3], steps: usize) -> (String, i128) {
    assert!(steps <= STEPS && y.iter().all(|&a| (-2..=6).contains(&a)));
    let [p, q, r] = y.map(i128::from);
    let s = p + q + r;
    let c = p * q + q * r + r * p;
    let mut left = 0;
    let width = 1 + p.max(q).max(r).max(0);
    let mut signs = String::new();
    for j in 1..=steps {
        // det(t A-K) = 3t² - 2st + c, half its derivative is 3t-s.
        let d = 1_i128 << j;
        left *= 2;
        let w = left + width;
        let det = 3 * w * w - 2 * s * w * d + c * d * d;
        let derivative = 3 * w - s * d;
        let code = if det <= 0 || derivative <= 0 {
            'F'
        } else if w * det < derivative * d * d {
            'R'
        } else {
            'L'
        };
        if code != 'L' {
            left = w;
        }
        signs.push(code);
    }
    (signs, left + width)
}

pub fn labels(g: usize) -> Vec<Vec<i64>> {
    assert!((1..=4).contains(&g));
    let mut result = Vec::new();
    for line in include_str!("../../data/labels.tsv").lines().skip(1) {
        let mut fields = line.split('\t');
        if fields.next().unwrap().parse::<usize>().unwrap() != g {
            continue;
        }
        assert_eq!(
            fields.next().unwrap().parse::<usize>().unwrap(),
            result.len() + 1
        );
        let v: Vec<_> = fields
            .next()
            .unwrap()
            .split_whitespace()
            .map(|v| v.parse::<i64>().unwrap())
            .collect();
        assert_eq!(v.len(), 2 * g);
        assert!(fields.next().is_none());
        result.push(v);
    }
    assert_eq!(result.len(), g * (g + 1) + 1);
    result
}

fn pairing(u: &[i64], v: &[i64]) -> i64 {
    let g = u.len() / 2;
    (0..g).map(|i| u[i] * v[i + g] - u[i + g] * v[i]).sum()
}

fn weight(v: &[i64]) -> i64 {
    v.iter().map(|x| x * x).sum()
}

/// Symmetric maximum-pivot rotations. Return an approximation, never a sign certificate.
pub fn threshold(g: usize, unit: bool) -> f64 {
    let v = labels(g);
    let n = v.len();
    let mut m: Vec<Vec<_>> = v
        .iter()
        .map(|a| {
            v.iter()
                .map(|b| {
                    let w = if unit { weight(a) * weight(b) } else { 1 };
                    pairing(a, b).pow(2) as f64 / w as f64
                })
                .collect()
        })
        .collect();
    for _ in 0..(100 * n * n) {
        let (mut p, mut q, mut high) = (0, 1, 0.0);
        for (i, row) in m.iter().enumerate() {
            for (j, x) in row.iter().enumerate().skip(i + 1) {
                if x.abs() > high {
                    (p, q, high) = (i, j, x.abs());
                }
            }
        }
        if high < 1e-16 {
            let mut eigen: Vec<_> = (0..n).map(|i| m[i][i]).collect();
            eigen.sort_by(f64::total_cmp);
            assert!(eigen[n - 1] > 0.0 && eigen[n - 2] < 0.0);
            return -1.0 / eigen[n - 2];
        }
        let x = m[p][p];
        let y = m[q][q];
        let b = m[p][q];
        let angle = (2.0 * b).atan2(x - y) / 2.0;
        let (s, c) = angle.sin_cos();
        m[p][p] = x * c * c + 2.0 * b * s * c + y * s * s;
        m[q][q] = y * c * c - 2.0 * b * s * c + x * s * s;
        m[p][q] = 0.0;
        m[q][p] = 0.0;
        let changed: Vec<_> = m
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != p && *i != q)
            .map(|(i, row)| (i, c * row[p] + s * row[q], c * row[q] - s * row[p]))
            .collect();
        for (i, u, v) in changed {
            m[i][p] = u;
            m[i][q] = v;
            m[p][i] = u;
            m[q][i] = v;
        }
    }
    panic!("rotation limit")
}

/// Two generalized eigenvalues of (K,A). Solve the scalar trace equation on their right.
pub fn solve(y: [f64; 3]) -> [f64; 3] {
    let [a, b, c] = y;
    let center = (a + b + c) / 3.0;
    let spread = ((a - b).powi(2) + (b - c).powi(2) + (a - c).powi(2)).sqrt() / 18_f64.sqrt();
    let (r, s) = (center + spread, center - spread);
    let mut lo = r.max(0.0);
    let mut hi = lo + 1.0;
    for _ in 0..90 {
        let x = (lo + hi) * 0.5;
        if x == lo || x == hi {
            break;
        }
        if 0.5 / (x - r) + 0.5 / (x - s) > x {
            lo = x;
        } else {
            hi = x;
        }
    }
    let (p, q, t) = (2.0 * hi - a - c, 2.0 * hi - b - c, hi - c);
    let d = p * q - t * t;
    assert!(p > 0.0 && d > 0.0);
    [q / d, -t / d, p / d]
}

/// Composite Simpson control for the standard normal tail on the card examples.
pub fn tail(energy: f64) -> f64 {
    assert!(energy > 0.0);
    let count = 4096_u32;
    let step = 1.0 / (energy.sqrt() * f64::from(count));
    let s: f64 = (0..=count)
        .map(|k| {
            let w = if k == 0 || k == count {
                1.0
            } else if k % 2 == 1 {
                4.0
            } else {
                2.0
            };
            w * (-0.5 * (f64::from(k) * step).powi(2)).exp()
        })
        .sum();
    0.5 - s * step / (3.0 * std::f64::consts::TAU.sqrt())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn open_lower_closed_upper() {
        assert_eq!(trace([0, 0, 0], 4), ("RRRR".to_string(), 16));
        assert_eq!(trace([1, 1, 2], 0).1, 3);
        assert_eq!(trace([6, 6, 6], 1).0, "F");
    }
    #[test]
    fn two_scales() {
        assert!((threshold(1, false) - 1.0).abs() < 1e-12);
        assert!((threshold(1, true) - 1.0 - 3.0_f64.sqrt()).abs() < 1e-12);
    }
    #[test]
    fn fit_exchange() {
        for t in [1.0, 2.0, 10.0] {
            let [a, b, c] = solve([3.0 * t - 0.5 / t, 3.0 * t - 1.0 / t, 3.0 * t]);
            assert!((a - 2.0 * t).abs() < 1e-9 && b.abs() < 1e-9 && (c - t).abs() < 1e-9);
        }
        assert!(solve([2.5, 2.0, 4.0])[1] > 0.64);
    }
    #[test]
    fn normal_at_one() {
        assert!((tail(1.0) - 0.158_655_253_931_457).abs() < 2e-14);
    }
    #[test]
    #[should_panic]
    fn excess_depth_rejected() {
        let _ = trace([1, 2, 3], STEPS + 1);
    }
}
