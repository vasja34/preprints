//! Logarithmic evaluation of the finite inequalities and exact controls.

use std::f64::consts::{LN_2, TAU};

/// Logs are used until the last step. This is an independent numerical
/// check, not the enclosure algorithm used for the printed inequalities.
pub fn logs(ell: u32, h: u32, a: f64, u: f64, w: f64, d: f64) -> Option<[f64; 11]> {
    if !(2..=1024).contains(&ell)
        || h < 3
        || (ell < 32 && h > 1u32 << ell)
        || !(a > 0. && a < 1. && u > 0. && w > 0. && d > 0.)
    {
        return None;
    }
    let sigma = ((1. - a) * (1. + a)).sqrt();
    let inv = 1. / (h as f64).sqrt();
    let rho = sigma.hypot(a * inv);
    let at = a * ((1. - inv) * (1. + inv)).sqrt();
    let beta = (-rho).mul_add(w, u) / at;
    let k = beta * rho / at - w;
    let v = (-a).mul_add(d, u) / sigma;
    if k <= 0. || v <= 0. || beta <= 0. {
        return None;
    }
    let lp = |x: f64| (ell as f64) * LN_2 - 0.5 * (TAU.ln() + x * x);
    let upper = |x: f64| lp(x) - x.ln();
    let lower = |x: f64| lp(x) + x.ln() - (x * x).ln_1p();
    let extra = (lp(w) + upper(beta) - k.ln()).exp();
    let loss = upper(w).exp() + extra + upper(u).exp();
    let prob = (4f64.ln() - lower(v)).exp() + (2f64.ln() - lower(d)).exp();
    let out = [
        beta,
        k,
        v,
        upper(u).exp(),
        upper(w).exp(),
        upper(beta).exp(),
        lower(v).exp(),
        lower(d).exp(),
        extra,
        loss,
        prob,
    ];
    out.iter().all(|x| x.is_finite() && *x > 0.).then_some(out)
}

fn choose(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    (1..=k.min(n - k)).fold(1, |c, i| c * (n + 1 - i) / i)
}

fn reduce(a: u64, b: u64) -> (u64, u64) {
    let (mut u, mut v) = (a, b);
    while v != 0 {
        (u, v) = (v, u % v);
    }
    (a / u, b / u)
}

/// Minimize the mean bill over all possible adjacent integer roots.
fn lights(n: u64, s: u64) -> (u64, u64) {
    let (a, b) = (1..n)
        .map(|j| {
            let den = 64 * j * (j + 1);
            let num = den + n * (n - 1) * s * s - 16 * j * n * s;
            (num, den)
        })
        .min_by(|&(a, b), &(c, d)| (a * d).cmp(&(b * c)))
        .unwrap();
    reduce(a, b)
}

/// Solve the binomial moment equations in descending order.
/// Work in units of 1 / q^h. Put the last atom at h or at n.
fn moment_law(n: u64, h: u64, q: u64, last: u64) -> Vec<u64> {
    let mut a = vec![0u64; n as usize + 1];
    a[last as usize] = choose(n, h) / choose(last, h);
    for j in (0..h).rev() {
        let desired = choose(n, j) * q.pow((h - j) as u32);
        let accounted = (j + 1..=n)
            .map(|k| a[k as usize] * choose(k, j))
            .sum::<u64>();
        a[j as usize] = desired.checked_sub(accounted).unwrap();
    }
    assert_eq!(a.iter().sum::<u64>(), q.pow(h as u32));
    a
}

/// Independent evaluation columns over the prime field of order 37.
fn rank(h: usize, ids: impl Iterator<Item = usize>) -> usize {
    let mut basis: Vec<Vec<usize>> = vec![vec![0; h]; h];
    let mut count = 0;
    for id in ids {
        let mut col = vec![1; h];
        for j in 1..h {
            col[j] = col[j - 1] * id % 37;
        }
        for (j, b) in basis.iter_mut().enumerate() {
            if col[j] == 0 {
                continue;
            }
            if b[j] == 0 {
                *b = col;
                count += 1;
                break;
            }
            let m = col[j];
            for t in j..h {
                col[t] = (b[j] * col[t] + 37 * 37 - m * b[t]) % 37;
            }
        }
    }
    count
}

fn tree(h: usize, n: usize) -> String {
    let j = (n - h).min(h / 2);
    let r1 = rank(h, 0..j);
    let r2 = rank(h, j..2 * j);
    let both = rank(h, 0..2 * j);
    assert_eq!(rank(h, j..h + j), h);
    assert_eq!(rank(h, (0..j).chain(2 * j..h + j)), h);
    let collapsed = r1 + r2 - both;
    let (a, b) = reduce((r1 + r2 - 2 * collapsed) as u64, ((h + j) * (h + j)) as u64);
    let q = h / 2 + 1;
    // Take the lesser of the two trace bounds before reduction.
    let (num, den) = if (n - h) * q < n {
        (2 * (n - h) * (n - h), n * n)
    } else {
        (2 * (n - h), n * q)
    };
    let (c, d) = reduce(num as u64, den as u64);
    assert!(a * d <= c * b);
    format!("T,{h},{n},{j},{a},{b},{c},{d}")
}

/// Generate exact records for fraction-by-fraction comparison.
pub fn records() -> Vec<String> {
    let mut rows = vec![];
    for n in 2..=24 {
        for s in 1..8 {
            let (a, b) = lights(n, s);
            rows.push(format!("L,{n},{s},{a},{b}"));
        }
    }
    for n in 3u64..=16 {
        for h in 3..=n.min(7) {
            for q in [n, 2 * n] {
                let mut first = moment_law(n, h, q, h);
                first.extend(moment_law(n, h, q, n));
                let masses = first.into_iter().map(|i| i.to_string()).collect::<Vec<_>>();
                rows.push(format!("P,{n},{h},{q},{}", masses.join(",")));
            }
        }
    }
    for h in 2..=14 {
        for n in h..=32 {
            rows.push(tree(h, n));
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn changed_reference() {
        let a = logs(256, 3, 0.4, 24., 19., 18.2).unwrap();
        assert!(a[9] < 0.008 && a[10] < 0.004);
        let b = logs(256, 4, 0.4, 24., 19., 18.2).unwrap();
        assert!(b[9] > 1500.);
        let c = logs(256, 4, 0.4, 24., 18.75, 18.2).unwrap();
        assert!(c[9] + c[10] < 1.);
        assert_eq!(b[10], c[10]);
        assert!(logs(256, 3, 0.4, 24., 26., 18.2).is_none());
    }
    #[test]
    fn fair_game() {
        assert_eq!(lights(4, 4), (1, 6));
        assert_eq!(lights(6, 4), (1, 8));
        assert_eq!(lights(5, 4), (1, 6));
    }
    #[test]
    fn two_laws() {
        assert_eq!(moment_law(8, 3, 8, 3), [168, 232, 56, 56, 0, 0, 0, 0, 0]);
        assert_eq!(moment_law(8, 3, 8, 8), [203, 112, 196, 0, 0, 0, 0, 0, 1]);
    }
    #[test]
    fn single_circuit() {
        assert_eq!(tree(3, 4), "T,3,4,1,1,8,1,8");
        assert_eq!(tree(4, 4), "T,4,4,0,0,1,0,1");
        assert_eq!(tree(4, 6), "T,4,6,2,1,9,2,9");
    }
}
