//! Independent controls by word enumeration, angle geometry and series.
use std::f64::consts::{PI, SQRT_2};

/// Enumerate balanced increment words. Pair the ith rise with the ith fall.
pub fn walks(n: u32) -> Vec<String> {
    assert!(n <= 12);
    let mut rows = Vec::new();
    'next: for mut code in 0..3_u32.pow(n) {
        let (mut up, mut down) = (Vec::new(), Vec::new());
        let mut path = String::from("0");
        for j in 1..=n {
            match code % 3 {
                0 => down.push(j),
                2 => up.push(j),
                _ => (),
            }
            code /= 3;
            if down.len() > up.len() {
                continue 'next;
            }
            path.push((b'0' + (up.len() - down.len()) as u8) as char);
        }
        if up.len() != down.len() {
            continue;
        }
        let pairs: Vec<_> = up.iter().zip(&down).collect();
        for (j, b) in path.bytes().enumerate() {
            let edges = pairs
                .iter()
                .filter(|(a, c)| **a <= j as u32 && (j as u32) < **c)
                .count();
            assert_eq!(b - b'0', edges as u8);
        }
        let joined = pairs
            .iter()
            .map(|(a, b)| format!("{a}-{b}"))
            .collect::<Vec<_>>()
            .join(" ");
        rows.push(format!("{path} {joined}"));
    }
    rows.sort();
    rows
}

/// Upper tail by the power series of the integrated normal density.
fn q(x: f64) -> f64 {
    assert!((0.0..=3.0).contains(&x));
    let mut s = 0.0;
    let mut term = x;
    for i in 0..44 {
        s += term / f64::from(2 * i + 1);
        term *= -x * x / (2.0 * f64::from(i + 1));
    }
    0.5 - s / (2.0 * PI).sqrt()
}

/// Integrate the signed gain directly with a composite Simpson formula.
pub fn band(t: f64, h: f64) -> (f64, f64) {
    assert!((0.0..1.0).contains(&t) && t > 0.0 && h >= 0.0 && h <= 3.0 * t.sqrt());
    let bracket = |x: f64| q(x / SQRT_2) + q(x / t.sqrt()) + q(x) - 1.0;
    let f = |x: f64| bracket(x) * (-x * x / 4.0).exp() / PI.sqrt();
    let n = 1024;
    let step = h / f64::from(n);
    let area = (f(0.0)
        + f(h)
        + (1..n)
            .map(|i| {
                if i % 2 == 1 {
                    4.0 * f(step * f64::from(i))
                } else {
                    2.0 * f(step * f64::from(i))
                }
            })
            .sum::<f64>())
        * step
        / 3.0;
    let angle = |a: f64, b: f64| (a / b).sqrt().acos() / PI;
    let debit = (angle(2.0, 2.0 + t) + angle(2.0, 3.0) - angle(2.0 + t, 3.0)) / 2.0;
    let norm = (2.0 / PI).sqrt();
    let clip = |v: f64| norm * v.sqrt() * (-h * h / (2.0 * v)).exp() - 2.0 * h * q(h / v.sqrt());
    let range = norm * (2.0 * SQRT_2 + t.sqrt() + 1.0 + (1.0 - t).sqrt()) / 2.0;
    (
        area - debit,
        range - (2.0 * h + clip(2.0) + clip(t) + clip(1.0)),
    )
}

/// Newton's method for the zero of the bracket.
pub fn best(t: f64) -> f64 {
    let s = t.sqrt();
    let mut x = 0.0;
    let pdf = |v: f64| (-v * v / 2.0).exp() / (2.0 * PI).sqrt();
    for _ in 0..14 {
        let y = q(x / SQRT_2) + q(x / s) + q(x) - 1.0;
        x += y / (pdf(x / SQRT_2) / SQRT_2 + pdf(x / s) / s + pdf(x));
    }
    x
}

/// Positive series obtained by expanding exp(x v²).
fn integral(x: f64) -> f64 {
    assert!((0.0..=64.0).contains(&x));
    let mut term = (-x).exp();
    let mut sum = term;
    for i in 1..=200 {
        term *= x / f64::from(i);
        sum += term / f64::from(2 * i + 1);
    }
    sum
}

pub fn gain(r: f64, x: f64) -> f64 {
    r.sqrt() * integral(r * x) / integral(x)
}

pub fn controls() -> Vec<String> {
    let mut rows = walks(8);
    rows.extend(walks(10));
    for word in 0..32 {
        let a = word >> 2;
        let demand = u32::from(a != 0 && a != 7);
        let charge = if word & 1 == 1 {
            1
        } else if word & 2 == 2 {
            3 - (a as u32).count_ones()
        } else {
            (a as u32).count_ones()
        };
        assert!(demand <= charge);
        rows.push(format!("row {demand} {charge}"));
    }
    for t in [1.0 / 64.0, 1.0 / 25.0, 1.0 / 8.0, 1.0 / 4.0] {
        for j in [0, 4, 8, 14, 16, 20, 24, 32] {
            let (g, d) = band(t, f64::from(j) / 100.0);
            rows.push(format!("band {j} {g:.8} {d:.8}"));
        }
        rows.push(format!("best {:.8}", best(t)));
    }
    for r in [0.25, 0.5, 1.0, 2.0, 4.0] {
        for x in [0.0, 0.5, 1.0, 4.0, 8.0, 10.44, 16.0] {
            rows.push(format!("gain {:.7}", gain(r, x)));
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn counts() {
        assert_eq!(walks(4).len(), 9);
        assert_eq!(walks(10).len(), 2188);
    }
    #[test]
    fn sign() {
        let t = 1.0 / 64.0;
        let (g, d) = band(t, 0.16);
        assert!(g > 0.0049 && d > 0.0174);
        assert!(band(t, 0.0).0 < 0.0 && band(t, 0.32).0 < 0.0);
        assert!(band(t, best(t)).0 >= g);
    }
    #[test]
    fn prediction() {
        assert!(gain(0.25, 10.44) > 2.4173);
        assert!((gain(0.25, 8.0) * gain(4.0, 2.0) - 1.0).abs() < 1e-12);
    }
    #[test]
    #[should_panic]
    fn no_lag() {
        band(0.0, 0.16);
    }
}
