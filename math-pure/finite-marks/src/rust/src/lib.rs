//! Integer controls for finite shadows of the measurements and the prime streams.

fn ratio(a: i64, b: i64) -> String {
    assert!(a >= 0 && b > 0);
    let (mut x, mut y) = (a, b);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    if x == b {
        (a / b).to_string()
    } else {
        format!("{}/{}", a / x, b / x)
    }
}

// Construct reachable partial assignments by multiplying polynomials over the Boolean semiring.
fn optimum(masses: [i64; 4]) -> i64 {
    let total = masses.iter().sum::<i64>();
    let mut mask = 1u32;
    for m in masses {
        mask |= mask << m;
    }
    let best = (0..=total / 2)
        .rev()
        .find(|k| mask & (1 << k) != 0)
        .unwrap();
    total - best
}

fn levels(a: [i64; 4]) -> [i64; 7] {
    let last = if a[0] == 0 { 6 } else { a[0] - 1 };
    std::array::from_fn(|j| {
        let i = j as i64 + 1;
        let end = if j >= 3 {
            0
        } else if a[j + 1] == 0 {
            last
        } else {
            last.min(a[j + 1] - 1)
        };
        (end - i + 1).max(0) + i64::from(i > 1 && i <= last + 1)
    })
}

/// Generate comparison records using integer counts and closed formulas.
pub fn controls() -> Vec<String> {
    let mut rows = Vec::new();
    for n in 0..=4 {
        for code in 0..3i64.pow(n) {
            let mut rem = code;
            let mut units = 1;
            for bit in 0..n {
                units += (rem % 3) << bit;
                rem /= 3;
            }
            rows.push(format!("meter {n} {code} {}", ratio(units, 2 << n)));
        }
    }
    for n in 1..=8 {
        for tick in 0_i64..=48 {
            let j = (tick + 3) / 8;
            let high = 8 - (tick - 8 * j).abs();
            let size = 1_i64 << (n + j + 3);
            let k = size * size;
            let raw = size * high;
            rows.push(format!(
                "hat {n} {tick} {j} {} {k} {} {} {}",
                ratio(high, 8 * size),
                ratio(raw, 16),
                ratio(raw * 7 * 15 * 15, 16 * 8 * 16 * 16),
                ratio(raw * 3, 64)
            ));
        }
    }
    for code in 0..2401 {
        let a = std::array::from_fn(|j| code / 7_i64.pow(3 - j as u32) % 7);
        let [p, q, r, s, t, u, v] = levels(a);
        rows.push(format!("local {code} {p} {q} {r} {s} {t} {u} {v}"));
        if a.iter().sum::<i64>() <= 12 {
            rows.push(format!("risk {code} {}", ratio(optimum(a), 12)));
        }
    }
    for pos in -72_i64..=72 {
        let d = pos.rem_euclid(24);
        let even = d.min(24 - d);
        let w = |x: i64| ratio((12 - x).clamp(0, 4), 4);
        rows.push(format!("bands {pos} {} {}", w(even), w(12 - even)));
    }
    for a in 1_i64..=8 {
        for m in 0..=12 {
            rows.push(format!(
                "restart {a} {m} {} {}",
                ratio((8 - a).pow(m), 8_i64.pow(m)),
                ratio(8, a)
            ));
        }
    }
    for i in 1..=16 {
        for m in (1..=16_i64).chain([32, 64]) {
            rows.push(format!("gain {i} {m} {}", ratio(m.min(1 << i), 1 << i)));
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn indivisible() {
        assert_eq!(optimum([4, 4, 4, 0]), 8);
        assert_eq!(optimum([6, 4, 1, 1]), 6);
        assert_eq!(optimum([0; 4]), 0);
    }
    #[test]
    fn one_fresh_prime_each_time() {
        assert_eq!(levels([0, 1, 1, 1]), [0, 1, 1, 1, 1, 1, 1]);
        assert_eq!(levels([1, 0, 0, 0]), [0; 7]);
        assert_eq!(levels([3, 0, 0, 0]), [2, 2, 1, 0, 0, 0, 0]);
    }
    #[test]
    fn row_count() {
        let records = controls();
        assert_eq!(records.len(), 4767);
        assert!(records.iter().any(|line| line == "meter 3 19 5/8"));
        assert!(records.iter().any(|line| line == "restart 6 3 1/64 4/3"));
    }
}
