//! A bit-space calculation, the triangular defect and a coordinate search.
use std::collections::BTreeSet;

/// Compute image dimension by row reduction of the answer maps on the thirteen bits.
fn bits(mask: u8, alt: bool) -> u32 {
    let mut rows = Vec::new();
    if mask & 1 != 0 {
        rows.extend([2_u16, 4]);
        rows.extend((3..11).map(|i| 1 << i));
    }
    if mask & 2 != 0 {
        rows.extend([1_u16, 4, 1 << 11]);
        rows.extend((3..7).map(|i| 1 << i));
    }
    if mask & 4 != 0 {
        rows.extend(if alt {
            [3, 4, 1 << 12]
        } else {
            [1, 2, 1 << 12]
        });
        rows.extend((7..11).map(|i| 1 << i));
    }
    let mut pivots = [0; 13];
    let mut n = 0;
    for mut v in rows {
        while v > 0 {
            let k = v.trailing_zeros() as usize;
            if pivots[k] == 0 {
                pivots[k] = v;
                n += 1;
                break;
            }
            v ^= pivots[k];
        }
    }
    n
}

pub fn twice_delta(a: i32, b: i32, c: i32) -> i32 {
    let v = a + b + c;
    let overflow = (2 * a.max(b).max(c) - v).max(0);
    v * v - 2 * (a * a + b * b + c * c) + overflow * overflow
}

/// One derivative by summing over source origins and messages.
fn derivative(d: usize, x: &[f64; 8], occupied: &BTreeSet<usize>, t: bool) -> f64 {
    let delay = [0, 1, 3];
    let mut dsum = 0.0;
    for i in 0..3 {
        let base = d + 3 - delay[i];
        let cell = delay.map(|q| (base + q).checked_sub(3).unwrap_or(8));
        let a = cell.map(|j| if occupied.contains(&j) { x[j] } else { 0.0 });
        let v: f64 = a.iter().sum();
        let base_charge = if t && cell.iter().all(|j| occupied.contains(j)) {
            let m = a.iter().copied().fold(0.0_f64, f64::max);
            let level = (v - m).min(v / 2.0);
            v + level.max(a[i])
        } else {
            v + a[i]
        };
        let extra = if i == 0 {
            4.0 * (a[0] + v)
        } else {
            4.0 * (a[0] + a[i]) + a[i]
        };
        dsum += base_charge + extra;
    }
    dsum / 24.0
}

pub fn price(dates: &BTreeSet<usize>, alternative: bool) -> f64 {
    assert!(dates.iter().all(|&d| d < 8));
    let mut x = [0.0; 8];
    for _ in 0..100 {
        for &d in dates {
            let (mut lo, mut hi) = (0.0, 1.0);
            for _ in 0..46 {
                x[d] = (lo + hi) / 2.0;
                if derivative(d, &x, dates, alternative) < 1.0 {
                    lo = x[d];
                } else {
                    hi = x[d];
                }
            }
            x[d] = (lo + hi) / 2.0;
        }
        if dates
            .iter()
            .all(|&d| (derivative(d, &x, dates, alternative) - 1.0).abs() < 1e-12)
        {
            return x.iter().sum();
        }
    }
    panic!("coordinate residual exceeds tolerance")
}

pub fn controls() -> Vec<String> {
    let mut out = vec![];
    for m in 0..8 {
        let h = bits(m, false);
        assert_eq!(h, bits(m, true));
        out.push(format!("bits {m} {h}"));
    }
    for a in 0..=8 {
        for b in 0..=8 {
            for c in 0..=8 {
                out.push(format!("water {a} {b} {c} {}", twice_delta(a, b, c)));
            }
        }
    }
    for m in 0..256 {
        let s = (0..8)
            .filter(|&j| m & (1 << j) != 0)
            .collect::<BTreeSet<_>>();
        let count = (0..5).filter(|&j| m & (11 << j) == 11 << j).count();
        let d = price(&s, false);
        let t = price(&s, true);
        assert_eq!(d - t > 1e-8, count > 0);
        out.push(format!("days {m} {count} {d:.7} {t:.7}"));
    }
    for r in 3..25 {
        let n = f64::from(r);
        let totals = (n - 1.0) * (n * n + 3.0);
        let common = n * n;
        let added = (n - 1.0) * (4.0 * (n + 1.0) + n * n - 3.0 * n + 1.0);
        let base = common + (n - 1.0) * (n - n / (n - 1.0)).powi(2);
        let d = totals / (n * (n - 1.0).powi(2) + added);
        let t = totals / (base + added);
        out.push(format!("run {r} {d:.9} {t:.9}"));
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn word_dimensions() {
        assert_eq!(
            (0..8).map(|m| bits(m, true)).collect::<Vec<_>>(),
            [0, 10, 7, 12, 7, 12, 13, 13]
        );
    }
    #[test]
    fn heavy() {
        assert_eq!(twice_delta(3, 1, 1), 4);
        assert_eq!(twice_delta(1, 1, 1), 3);
        assert_eq!(twice_delta(0, 2, 1), 0);
    }
    #[test]
    fn calendar() {
        let s = BTreeSet::from([0, 1, 3]);
        let z = BTreeSet::from([0, 1, 2]);
        assert!((price(&s, false) - 636.0 / 275.0).abs() < 1e-11);
        assert!((price(&s, true) - 1200.0 / 527.0).abs() < 1e-11);
        assert_eq!(price(&z, true), price(&z, false));
    }
    #[test]
    #[should_panic]
    fn out_of_range() {
        price(&BTreeSet::from([0, 8]), true);
    }
}
