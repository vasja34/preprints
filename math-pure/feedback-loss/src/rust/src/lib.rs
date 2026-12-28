//! Independent column recursion and inverse of an integrated wrapped density.
use std::f64::consts::TAU;
pub type Grid = [[i32; 4]; 4];
pub const TOTAL: [i32; 4] = [6, 18, 18, 6];
pub const WINNER: Grid = [[0, 3, 3, 0], [5, 0, 12, 1], [1, 12, 0, 5], [0, 3, 3, 0]];

pub fn report(a: &Grid) -> (usize, i32) {
    let mut loss = 0;
    let mut balance = 0;
    let mut worst = 0;
    for (i, row) in a.iter().enumerate() {
        for (j, n) in row.iter().enumerate() {
            loss += n * (2 * i.abs_diff(j) as i32);
            balance += n * (2 * j as i32 - 3);
        }
        worst = worst.max(balance);
    }
    (loss as usize, worst)
}

pub fn census() -> [[u32; 145]; 2] {
    fn fill(j: usize, cap: [i32; 4], t: &mut Grid, hist: &mut [[u32; 145]; 2]) {
        if j == 3 {
            for (row, n) in t.iter_mut().zip(cap) {
                row[3] = n;
            }
            let (loss, excess) = report(t);
            hist[0][loss] += 1;
            if excess == 0 {
                hist[1][loss] += 1;
                if loss == 112 {
                    assert_eq!(t, &WINNER);
                }
            }
            return;
        }
        for a in 0..=cap[0].min(TOTAL[j]) {
            let rem = TOTAL[j] - a;
            for b in (rem - cap[2] - cap[3]).max(0)..=rem.min(cap[1]) {
                let m = rem - b;
                for c in (m - cap[3]).max(0)..=m.min(cap[2]) {
                    let inputs = [a, b, c, m - c];
                    let mut left = cap;
                    for (i, n) in inputs.into_iter().enumerate() {
                        t[i][j] = n;
                        left[i] -= n;
                    }
                    fill(j + 1, left, t, hist);
                }
            }
        }
    }
    let mut hist = [[0; 145]; 2];
    fill(0, TOTAL, &mut [[0; 4]; 4], &mut hist);
    hist
}

pub fn shifted(reverse: bool, t: i32) -> Grid {
    let mut z = WINNER;
    for (i, row) in z.iter_mut().enumerate() {
        if reverse {
            *row = [0; 4];
            row[3 - i] = TOTAL[i];
        }
        for a in row.iter_mut() {
            *a *= t;
        }
        row[i] += (144 - t) * TOTAL[i];
    }
    z
}

/// Integrate the direct Gaussian periodization, then interpolate its inverse
/// on uniform phase. Half a period of the squared transport error suffices.
pub fn cost(c: f64) -> f64 {
    assert!((0.8..=2.0).contains(&c));
    let n: usize = 32768;
    let dt = 2. * c / n as f64;
    let density = |x: f64| -> f64 {
        (-13..=13)
            .map(|k| (-0.5 * (x + 2. * c * k as f64).powi(2)).exp())
            .sum::<f64>()
            / TAU.sqrt()
    };
    let mut integrated = vec![0.; n + 1];
    let mut last = density(0.);
    for k in 1..=n {
        let v = density(k as f64 * dt);
        integrated[k] = integrated[k - 1] + 0.5 * dt * (v + last);
        last = v;
    }
    assert!((integrated[n] - 1.).abs() < 1e-11);
    let mut inv = vec![0.; n];
    let mut k = 0;
    for (i, u) in inv.iter_mut().enumerate() {
        let phase = i as f64 / n as f64;
        while integrated[k + 1] < phase {
            k += 1;
        }
        let a = (phase - integrated[k]) / (integrated[k + 1] - integrated[k]);
        *u = dt * (k as f64 + a);
    }
    let (before, after) = inv.split_at(n / 2);
    before
        .iter()
        .zip(after)
        .map(|(x, y)| (y - x - c).powi(2))
        .sum::<f64>()
        / (n / 2) as f64
}

/// Direct a-quadrature for the marked maximum, using a tabulated half-normal
/// integral. Concentrate nodes at t, where the upper branch goes to infinity.
pub fn endpoint() -> (f64, f64) {
    let density = |x: f64| 2.0 * (-0.5 * x * x).exp() / TAU.sqrt();
    let scale = 50000.0;
    let mut table = vec![0.; 450001];
    for i in 1..table.len() {
        table[i] = table[i - 1] + density((i as f64 - 0.5) / scale) / scale;
    }
    let cdf = |x: f64| -> f64 {
        let z = x * scale;
        let k = z as usize;
        if k + 1 >= table.len() {
            return 1.0;
        }
        table[k] + (z - k as f64) * (table[k + 1] - table[k])
    };
    let equations = |t: f64| {
        let mut lo = 0.0;
        let mut hi = 1.5;
        for _ in 0..48 {
            let m = (lo + hi) / 2.;
            if cdf(m) + cdf(t) < 1.0 {
                lo = m;
            } else {
                hi = m;
            }
        }
        let l = (lo + hi) / 2.;
        let start = (l * l + 2. * 2.0f64.ln()).sqrt();
        let mut price = 0.0;
        let mut area = 0.0;
        const N: usize = 1024;
        for i in 0..=N {
            let x = i as f64 / N as f64;
            let a = t * (1. - x.powi(4));
            let mass = cdf(a);
            let coeff = if i == 0 || i == N {
                1.
            } else if i % 2 == 1 {
                4.
            } else {
                2.
            };
            let w = coeff * 4. * t * x.powi(3) / (3. * N as f64);
            let mut left = start;
            let mut right = 10.;
            for _ in 0..46 {
                let v = (left + right) / 2.;
                let u = (-2. * ((density(l) - density(v)) * TAU.sqrt() * 0.5).ln()).sqrt();
                if cdf(v) - cdf(u) < mass {
                    left = v;
                } else {
                    right = v;
                }
            }
            let v = (left + right) / 2.;
            let u = (-2. * ((density(l) - density(v)) * TAU.sqrt() * 0.5).ln()).sqrt();
            area += w / (u + v);
            price += w * (1. - cdf(v));
        }
        (area, density(0.) + density(l) - 2. * price)
    };
    let mut lower = 0.9;
    let mut upper = 2.4;
    for _ in 0..41 {
        let t = (lower + upper) * 0.5;
        if equations(t).0 < 0.5 {
            lower = t;
        } else {
            upper = t;
        }
    }
    (lower, equations(lower).1)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compare_tables() {
        assert_eq!(report(&WINNER), (112, 0));
        assert_eq!(report(&shifted(false, 108)), (112 * 108, 0));
        assert!(report(&shifted(true, 120)).1 > 0);
    }
    #[test]
    fn all_tables() {
        let h = census();
        assert_eq!(h[0].iter().sum::<u32>(), 1_367_508);
        assert_eq!(h[1].iter().sum::<u32>(), 320_131);
        assert_eq!((h[0][144], h[1][112]), (49, 1));
        assert_eq!(h[1][113..].iter().sum::<u32>(), 0);
    }
    #[test]
    fn endpoint_check() {
        let (t, d) = endpoint();
        assert!((t - 1.33532014).abs() < 2e-7);
        assert!((d - 1.385315).abs() < 2e-7);
    }
    #[test]
    fn gaussian_check() {
        assert!((cost(1.) - 0.00004192306749).abs() < 1e-10);
    }
}
