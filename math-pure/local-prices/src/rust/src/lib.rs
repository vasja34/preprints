//! Independent calculation in the annihilator, using restrictions of maps to subspaces.
use std::collections::BTreeMap;

type Word = [u8; 5];
type Symbol = [u8; 2];
pub type Profile = BTreeMap<[u8; 5], u32>;

/// Polynomial multiplication modulo t^2+t+1.
fn product(x: u8, y: u8) -> u8 {
    let raw = (x * (y & 1)) ^ ((x << 1) * (y >> 1));
    if raw & 4 == 0 { raw } else { raw ^ 7 }
}

/// Coordinates in the dual of V. The sum of the four linear forms on K is zero.
/// Keep the second entry of observer 2 and the entries of observers 3 and 4.
fn restrictions(v: Word, setting: u8) -> [Symbol; 4] {
    let [b, c, d, h, k] = v;
    let value = if setting < 2 {
        [product(2 + setting, h), h, k]
    } else {
        let a = (setting - 2) / 4;
        let t = (setting - 2) % 4;
        [h, k, product(h, a) ^ product(k, t)]
    };
    [
        [c ^ value[1], b ^ d ^ value[2]],
        [c ^ value[0], b],
        [c, d],
        [h, k],
    ]
}

/// Enumerate each subspace from the last nonzero coordinate of each basis row.
/// Only free positions to the left of the new pivot are used.
fn visit(mut callback: impl FnMut(&[Word])) {
    for bits in 0u32..32 {
        let mut rows = Vec::new();
        let mut variable = Vec::new();
        for pivot in 0..5 {
            if bits & (1 << pivot) == 0 {
                continue;
            }
            let mut v = [0; 5];
            v[pivot] = 1;
            for j in 0..pivot {
                if bits & (1 << j) == 0 {
                    variable.push((rows.len(), j));
                }
            }
            rows.push(v);
        }
        for mut index in 0..4usize.pow(variable.len() as u32) {
            for &(i, j) in &variable {
                rows[i][j] = (index % 4) as u8;
                index /= 4;
            }
            callback(&rows);
        }
    }
}

fn projection_dim(basis: &[[Symbol; 4]], i: usize) -> u8 {
    let Some([a, b]) = basis.iter().map(|r| r[i]).find(|p| *p != [0, 0]) else {
        return 0;
    };
    if basis
        .iter()
        .any(|r| product(a, r[i][1]) != product(b, r[i][0]))
    {
        2
    } else {
        1
    }
}

/// Keep all four entries separately so that a permutation could not pass unnoticed.
pub fn profile(key: u8) -> Option<Profile> {
    if key >= 18 {
        return None;
    }
    let mut out = Profile::new();
    visit(|rows| {
        let images: Vec<_> = rows.iter().map(|v| restrictions(*v, key)).collect();
        let mut signature = [0; 5];
        signature[0] = 5 - rows.len() as u8;
        for i in 0..4 {
            signature[i + 1] = 2 - projection_dim(&images, i);
        }
        *out.entry(signature).or_default() += 1;
    });
    Some(out)
}

pub type Ratio = (i64, i64);
fn reduce(a: i64, b: i64) -> Ratio {
    let (mut x, mut y) = (a.abs(), b);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (a / x, b / x)
}

fn next((p, q): Ratio) -> Ratio {
    (q - p, 3 * q - 4 * p)
}

/// Iterate the integer lattice pairs, then count actual dimensions of each block.
/// Our finite comparison covers the declared d=1,...,25 only.
pub fn boundary(d: i64, ambient: i64) -> Option<[Ratio; 3]> {
    if !(1..=25).contains(&d) || !(2 * d..=3 * d).contains(&ambient) {
        return None;
    }
    let low = if ambient == 2 * d {
        (1, 2)
    } else {
        let mut high = (1, 3);
        let mut lower = (3, 8);
        while lower.1 * d > lower.0 * ambient {
            (high, lower) = (lower, next(high));
        }
        let count_high = lower.0 * ambient - lower.1 * d;
        let count_low = high.1 * d - high.0 * ambient;
        assert!(count_high >= 0 && count_low >= 0);
        assert_eq!(count_high * high.0 + count_low * lower.0, d);
        assert_eq!(count_high * high.1 + count_low * lower.1, ambient);
        reduce(
            count_high * high.0 * high.0 * lower.1 + count_low * lower.0 * lower.0 * high.1,
            d * high.1 * lower.1,
        )
    };
    let a = 3 * d - ambient;
    let b = ambient - 2 * d;
    let high = reduce(3 * a + 2 * b, 6 * d);
    let graph = reduce((16 * low.0 - 4 * low.1) * d, ambient * low.1);
    Some([low, high, graph])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fourth() {
        let first = profile(0).unwrap();
        let second = profile(2).unwrap();
        assert_eq!(first.values().sum::<u32>(), 12278);
        assert_eq!(second.values().sum::<u32>(), 12278);
        assert!(first.contains_key(&[2, 1, 1, 1, 1]));
        assert!(!second.contains_key(&[2, 1, 1, 1, 1]));
        assert!(second.contains_key(&[3, 1, 1, 1, 2]));
        assert!(profile(18).is_none());
    }
    #[test]
    fn three_prices() {
        assert_eq!(boundary(5, 13), Some([(77, 200), (2, 5), (54, 65)]));
        assert_eq!(boundary(2, 5), Some([(2, 5), (5, 12), (24, 25)]));
        assert_eq!(boundary(1, 2), Some([(1, 2), (1, 2), (2, 1)]));
        assert_eq!(boundary(0, 0), None);
        assert_eq!(boundary(25, 76), None);
        assert_eq!(boundary(26, 67), None);
    }
    #[test]
    fn order() {
        for d in 1..=25 {
            for m in 2 * d..=3 * d {
                let [(a, b), (c, e), _] = boundary(d, m).unwrap();
                assert!(a * m >= d * b && a * e <= b * c);
            }
        }
    }
}
