//! Integer controls using shortest paths, chord deficits and component merging.

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn larger(best: &mut (i64, i64), a: i64, b: i64) {
    assert!(b > 0 && a >= 0);
    if a * best.1 > b * best.0 {
        let d = gcd(a, b);
        *best = (a / d, b / d);
    }
}

// Travelling from zero to reciprocal 1/j costs j when the gap is allowed.
// Each state compares every earlier endpoint, without taking a greedy step.
fn shortest(scale: i64) -> i64 {
    let mut dp = vec![i64::MAX / 4; (scale + 1) as usize];
    for j in (1..=scale).rev() {
        let mut cost = if 4 * j >= scale { j } else { i64::MAX / 4 };
        if cost > j {
            for k in j + 1..=scale {
                if (j + 1..k).all(|x| scale * (x - j) * (k - x) <= x * x * (k - j)) {
                    cost = cost.min(j + dp[k as usize]);
                }
            }
        }
        dp[j as usize] = cost;
    }
    dp[1]
}

fn scan(scale: i64, length: i64, u: i64) -> (i64, i64, i64) {
    // Work in units of 1/(8*length). Grow the next interval by single integers.
    let y = |i: i64| u * i.min(length);
    let unit = 8 * length;
    let mut xs = vec![0i64, 1];
    loop {
        let j = xs[xs.len() - 1];
        let i = xs[xs.len() - 2];
        let slope_den = (j - i) * unit;
        let gain = scale * (y(j) - y(i));
        if gain <= slope_den {
            break;
        }
        let mut gap = 1;
        while gap * (2 * gain - slope_den) < j * slope_den {
            gap += 1
        }
        if j + gap > scale {
            break;
        }
        xs.push(j + gap);
    }
    let mut best = (0, 1);
    for q in 1..=scale.max(length) {
        // Use the chord endpoints surrounding q. Compare to the whole hidden law.
        let lo = *xs.iter().filter(|&&i| i <= q).max().unwrap();
        let hi = xs.iter().find(|&&i| i > q).copied().unwrap_or(q + 1);
        let v = if hi > *xs.last().unwrap() {
            y(lo)
        } else {
            y(hi)
        };
        let diff = (hi - lo) * y(q) - ((hi - q) * y(lo) + (q - lo) * v);
        larger(&mut best, diff, (hi - lo) * unit * q);
    }
    assert!(best.0 * scale <= best.1);
    (xs.iter().sum(), best.0, best.1)
}

const DEGS: [i64; 7] = [1, 1, 3, 16, 16, 16, 32];
const WEIGHT: i64 = 120;
const GRID: i64 = 80;

fn atom(n: usize) -> (usize, i64) {
    match n {
        0..=11 => (n / 4, [1, 4, 5, 16][n % 4]),
        12..=19 => (3 + (n - 12) / 2, 1 + (n % 2) as i64),
        20 => (7, 1), // generic part
        _ => panic!("unknown test atom"),
    }
}

fn complete(indices: [usize; 3]) -> (i64, i64) {
    let hidden = indices.map(atom);
    let axes: [&[i64]; 7] = [
        &[0, 20, 40, 80],
        &[0, 20, 40, 80],
        &[0, 40, 80],
        &[0],
        &[0],
        &[0, 80],
        &[0],
    ];
    let mut mass = [[0i64; 4]; 7];
    // Collapse each atom directly onto the adjacent grid. Skip two intermediate
    // factors. This route never uses finite differences of total chord slopes.
    for (i, len) in hidden {
        if i >= DEGS.len() || axes[i].len() < 2 {
            continue;
        }
        let loc = GRID / len;
        let x = axes[i];
        let end = x.iter().position(|&y| y >= loc).unwrap();
        let delta = x[end] - x[end - 1];
        assert_eq!(40 * (loc - x[end - 1]) % delta, 0);
        let right = 40 * (loc - x[end - 1]) / delta;
        mass[i][end] += right;
        if end > 1 {
            mass[i][end - 1] += 40 - right
        }
    }
    let total = mass.iter().flatten().sum::<i64>();
    let remain = WEIGHT - total;
    let rescale = 2 * total.max(1);
    let reserve = (WEIGHT / 2 - total).max(0);
    let mut debit = reserve * 2 * rescale;
    let mut from_zero = [0i64; 3];
    for (f, h) in from_zero.iter_mut().enumerate() {
        let v = mass[f][1];
        *h = (v * rescale).min(remain * rescale / 2).min(2 * remain * v);
        debit += *h;
    }
    assert!(debit <= remain * rescale);
    let mut best = (0, 1);
    for (f, &d) in DEGS.iter().enumerate() {
        // No true atom is below 1/16. A first-gap merge has location at
        // least 1/12, so after the sixteenth exponent both curves are linear.
        for j in 1..=16 {
            let original = hidden
                .iter()
                .filter(|(i, _)| *i == f)
                .map(|&(_, len)| GRID.min((GRID / len) * j) * 40 * rescale)
                .sum::<i64>();
            let mut predicted = match f {
                3 | 4 => GRID * reserve * rescale,
                _ => 0,
            };
            for (k, ends) in axes[f].windows(2).enumerate() {
                let (a, b) = (ends[0], ends[1]);
                let right = mass[f][k + 1] * rescale;
                predicted += right * GRID.min(j * b);
                if f < 3 && j * a < GRID && GRID < j * b {
                    let h = if k == 0 {
                        from_zero[f]
                    } else {
                        mass[f][k] * rescale / 2
                    };
                    predicted += (h * (GRID - j * a)).min((right / 2) * (j * b - GRID));
                }
            }
            if axes[f].contains(&(GRID / j)) && GRID % j == 0 {
                assert_eq!(predicted, original);
            }
            larger(
                &mut best,
                (original - predicted).abs(),
                WEIGHT * rescale * GRID * j * d,
            );
        }
    }
    assert!(32 * best.0 <= best.1);
    best
}

fn graph(mut code: u32) -> u32 {
    let mut sets = [0, 1, 2, 3];
    let mut used = 0;
    for a in 0..4 {
        for b in a + 1..4 {
            let (u, v) = (sets[a], sets[b]);
            if !code.is_multiple_of(3) && u != v {
                used += 1;
                for i in &mut sets {
                    if *i == u {
                        *i = v
                    }
                }
            }
            code /= 3;
        }
    }
    used
}

pub fn controls() -> Vec<String> {
    let mut out = vec![];
    for scale in 2..=256 {
        out.push(format!("grid {scale} {}", shortest(scale)));
    }
    for d in [16, 32, 64] {
        for i in 1..=32 {
            for u in [2, 5, 8] {
                let (w, a, b) = scan(d, i, u);
                out.push(format!("sparse {d} {i} {u} {w} {a}/{b}"));
            }
        }
    }
    for a in 0..=20 {
        for b in a..=20 {
            for c in b..=20 {
                let (n, d) = complete([a, b, c]);
                out.push(format!("complete {a} {b} {c} {n}/{d}"));
            }
        }
    }
    for g in 0..729 {
        out.push(format!("graph {g} {}", graph(g)));
    }
    assert_eq!(out.len(), 3043);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn purchase() {
        assert_eq!(shortest(16), 7);
        assert_eq!(scan(16, 5, 5), (16, 1, 80));
    }
    #[test]
    fn hidden() {
        assert_eq!(complete([20; 3]), (1, 32));
        assert_eq!(complete([3; 3]), (1, 32));
        assert_eq!(graph(0), 0);
        assert_eq!(graph(728), 3);
    }
    #[test]
    fn all() {
        assert_eq!(controls().len(), 3043);
    }
}
