//! Exact four-bit calculations using loads and quadratic layers.
use std::collections::BTreeSet;

pub fn coordinates(key: usize, [a, b, c, d]: [i64; 4]) -> [i64; 4] {
    match key {
        0 => [a + b + c, a + d, b + d, c],
        1 => [d, a + b + d, a + c, b + c],
        _ => panic!("unknown list"),
    }
}
pub fn prices(s: [i64; 4]) -> ([i64; 5], i64) {
    let mut order = s;
    order.sort_unstable_by(|a, b| b.cmp(a));
    let mut out = [0; 5];
    for (j, v) in order.iter().enumerate() {
        out[j + 1] = out[j] + v;
    }
    (out, s.iter().map(|r| r * r).sum())
}

/// The sign of the corner is immaterial at equality. Units are 1/64.
pub fn augmented(s: [i64; 4], quarter: i64) -> i64 {
    s.into_iter()
        .map(|r| {
            let v = 4 * r;
            2 * ((v + quarter).pow(2) + (v - quarter).max(0).pow(2))
        })
        .sum()
}
pub fn gap(s: [i64; 4], j: i64) -> [i64; 4] {
    let e = |k| augmented(s, 4 * j + k);
    [
        e(1),
        e(2),
        e(3),
        s.into_iter().filter(|v| *v > j).count() as i64,
    ]
}

/// Weights and thresholds measured in sixths. The returned total is in 1/36.
pub fn contact(key: usize) -> i64 {
    let (w, t) = if key == 0 {
        ([12, 12, 24, 12], 36)
    } else {
        ([16, 16, 23, 7], 35)
    };
    let r = coordinates(key, w);
    let mut x = [0; 4];
    let mut y = [0; 4];
    for i in 0..4 {
        if r[i] >= t {
            x[i] = r[i];
            y[i] = t;
        } else {
            assert_eq!((r[i] + t) % 2, 0);
            x[i] = (r[i] + t) / 2;
            y[i] = x[i];
        }
    }
    let paid = if key == 0 {
        [x[0] + x[1], x[0] + x[2], x[0] + x[3], x[1] + x[2]]
    } else {
        [x[1] + x[2], x[1] + x[3], x[2] + x[3], x[0] + x[1]]
    };
    assert_eq!(paid, [78, 78, 78, 60]);
    assert_eq!(y.iter().sum::<i64>(), 126);
    let value = w.into_iter().zip(paid).map(|(v, p)| v * p).sum::<i64>() + t * 126;
    assert_eq!(value, x.into_iter().chain(y).map(|v| v * v).sum::<i64>());
    value
}

// A group element is a rotation in 0..k, preceded or not by a reflection.
// Composition uses the sign of the left factor.
fn mul(k: usize, a: usize, b: usize) -> usize {
    let shift = if a < k { b % k } else { k - b % k };
    ((a / k) ^ (b / k)) * k + (a % k + shift) % k
}
pub type PairRow = (usize, usize, usize, usize);
pub fn group_pairs(k: usize) -> (usize, Vec<PairRow>) {
    assert!(k == 3 || k == 4);
    let q = 2 * k;
    let mut rows = Vec::new();
    let mut different = 0;
    for a in 0..q {
        for b in 0..q {
            let c = mul(k, a, b);
            different += usize::from(c != mul(k, b, a));
            for w in 0..q {
                let mut point = [0; 10];
                for (j, v) in [0, a, b, c, a * q + b].into_iter().enumerate() {
                    point[j] = v;
                    point[5 + j] = w * q * q + v;
                }
                rows.push(point);
            }
        }
    }
    // Predict the meet by the diamond order. Verify the joint count independently.
    let height = |i: usize| [0u32, 1, 1, 1, 2][i % 5] + (i / 5) as u32;
    let mut table = Vec::new();
    for i in 0..10 {
        for j in i..10 {
            let meet = match (i % 5, j % 5) {
                (0, _) | (_, 0) => 0,
                (4, 4) => 2,
                (4, _) | (_, 4) => 1,
                (x, y) => u32::from(x == y),
            } + u32::from(i >= 5 && j >= 5);
            let joint = rows
                .iter()
                .map(|r| (r[i], r[j]))
                .collect::<BTreeSet<_>>()
                .len();
            assert_eq!(joint * q.pow(meet), q.pow(height(i) + height(j)));
            table.push((i, j, joint, q.pow(meet)));
        }
    }
    (different, table)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_curve_energy() {
        let a = coordinates(0, [2, 2, 4, 2]);
        let b = coordinates(1, [2, 2, 4, 2]);
        assert_eq!(prices(a), ([0, 8, 12, 16, 20], 112));
        assert_eq!(prices(b), ([0, 6, 12, 18, 20], 112));
        assert_eq!(augmented(a, 24), 250 * 64);
        assert_eq!(augmented(b, 24), 248 * 64);
        assert_eq!(contact(0), 250 * 36);
        assert_eq!(contact(1), 760 * 12);
    }
    #[test]
    fn constant_and_zero() {
        for s in [[0; 4], [1, 3, 1, 2], [8, 4, 4, 4], [2, 6, 6, 6]] {
            for j in 0..=12 {
                let [u, v, w, n] = gap(s, j);
                assert_eq!(u - 2 * v + w, 4 * (4 + n));
            }
        }
    }
    #[test]
    fn dihedral() {
        for (k, n) in [(3, 18), (4, 24)] {
            let (count, data) = group_pairs(k);
            assert_eq!(count, n);
            assert_eq!(data.len(), 55);
        }
    }
}
