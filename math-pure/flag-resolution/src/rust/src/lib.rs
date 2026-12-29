//! Independent integer reconstructions of the three finite tests.
//! No sampled randomness, numerical library or precomputed rank table is used.

use std::fmt::Write;

/// Count strictly lost signed midpoints at each threshold, then sum the
/// contributions of the five rows, in units of 1/30.
fn grid(cuts: &[i32]) -> i32 {
    let drops = [7, 4, 2, 1, 1, 0];
    drops
        .windows(2)
        .enumerate()
        .map(|(index, w)| {
            let k = index as i32 + 1;
            let lost: i32 = cuts
                .iter()
                .map(|&x| (-k..k).filter(|&j| 2 * j + 1 < 2 * x).count() as i32)
                .sum();
            (w[0] - w[1]) * (2 * k - lost).max(0)
        })
        .sum()
}

type Eqn = [i32; 6];

// Each difference below is taken modulo p. Cross multiplication avoids
// division, also in characteristic two. The fixtures use only 2, 3 and 5.
fn nullity(mut rows: Vec<Eqn>, d: usize, p: i32) -> usize {
    let mut rank = 0;
    for col in 0..d {
        let Some(pivot) = (rank..rows.len()).find(|&i| rows[i][col].rem_euclid(p) != 0) else {
            continue;
        };
        rows.swap(pivot, rank);
        let lead = rows[rank];
        for v in &mut rows[rank + 1..] {
            let first = v[col];
            for j in col..d {
                v[j] = (lead[col] * v[j] - first * lead[j]).rem_euclid(p);
            }
        }
        rank += 1;
    }
    d - rank
}

fn choose(n: usize, k: usize) -> i32 {
    if k > n {
        return 0;
    }
    (1..=k).fold(1, |v, j| v * (n + 1 - j) / j) as i32
}

fn condition(label: usize, k: usize, d: usize) -> Eqn {
    let mut v = [0; 6];
    match label {
        0 => v[k] = 1,
        // Coefficient k of P(1+X), with no division by a field factorial.
        1 => {
            for (i, x) in v.iter_mut().enumerate().take(d) {
                *x = choose(i, k);
            }
        }
        2 => v[d - 1 - k] = 1,
        _ => unreachable!(),
    }
    v
}

fn special(label: usize, k: usize) -> Eqn {
    let lines = [
        [[1, 0, 0, 0], [0, 1, -1, 0], [0, 0, 0, 1]],
        [[0, 1, 0, 0], [0, 0, 0, 1], [1, 0, -1, 0]],
        [[0, 0, 1, 0], [-1, 0, 0, 1], [1, -1, 0, 0]],
    ];
    let mut result = [0; 6];
    result[..4].copy_from_slice(&lines[label][k]);
    result
}

fn window(p: i32, row: usize, cuts: [i32; 3]) -> usize {
    let mid = [1, 1, 2, 2, 2, 2, 3][row];
    let mut rows = Vec::new();
    for (label, x) in cuts.into_iter().enumerate() {
        if x == 2 {
            continue; // absent
        }
        if (3..=5).contains(&row) {
            for k in 0..(x + 2) as usize {
                rows.push(special((label + 6 - row) % 3, k));
            }
        } else {
            // Doubled scores. Exactly one positive score inside the
            // window unless this is the first row.
            let scores = (0..mid).flat_map(|j| {
                let point = if row != 0 && j == 0 { 1 } else { 4 };
                [-point, point]
            });
            let lost = scores.filter(|&t| t < 2 * x).count();
            rows.extend((0..lost).map(|k| condition(label, k, 2 * mid)));
        }
    }
    nullity(rows, 2 * mid, p)
}

// For each of the 4^m midpoint assignments build every count from scratch.
// A cut numerator is 4*m*x. The score numerators below are in eighths of
// cell width, so no cut lies on a sampled midpoint.
fn census(m: i32) -> Vec<[i32; 57]> {
    let r = 4 * (m + 1);
    let mut result = Vec::new();
    for code in 0..4_i32.pow(m as u32) {
        let mut points = Vec::new();
        let mut key = code;
        for j in 0..m {
            let t = 8 * j + 2 * (key % 4) + 1;
            points.extend([-t, t]);
            key /= 4;
        }
        let mut counts = [0; 57];
        for a in -r..=r {
            counts[(a + r) as usize] = points.iter().filter(|&&x| x >= 2 * a).count() as i32;
        }
        result.push(counts);
    }
    result
}

fn readings(m: i32, table: &[[i32; 57]], coords: [i32; 3]) -> [i32; 7] {
    let d = 2 * m;
    let [x, y, z] = coords.map(|t| (t + 4 * (m + 1)) as usize);
    let mut totals = [0; 7];
    for w in table {
        let (a, b, c) = (w[x], w[y], w[z]);
        let sums = [
            a,
            b,
            c,
            (a + b - d).max(0),
            (a + c - d).max(0),
            (b + c - d).max(0),
            (a + b + c - 2 * d).max(0),
        ];
        for (counter, value) in totals.iter_mut().zip(sums) {
            *counter += value;
        }
    }
    for item in &mut totals {
        let count = table.len() as i32;
        assert_eq!(64 * (*item) % count, 0);
        *item = 64 * (*item) / count;
    }
    totals
}

/// Emit deterministic ASCII records in lexicographic order within each block.
pub fn emit() {
    let mut out = String::new();
    for k in 1..=3 {
        for mut code in 0..13_i32.pow(k) {
            let mut cuts = vec![0; k as usize];
            for t in cuts.iter_mut().rev() {
                *t = code % 13 - 6;
                code /= 13;
            }
            write!(out, "grid {k}").unwrap();
            for t in &cuts {
                write!(out, " {t}").unwrap();
            }
            writeln!(out, " {}", grid(&cuts)).unwrap();
        }
    }
    for p in [2, 3, 5] {
        for i in 0..7 {
            for k in 0..63 {
                let (a, b, c) = (k / 16 - 1, (k / 4) % 4 - 1, k % 4 - 1);
                writeln!(out, "field {p} {i} {a} {b} {c} {}", window(p, i, [a, b, c])).unwrap();
            }
        }
    }
    for m in [3, 6] {
        let table = census(m);
        let r = 4 * (m + 1);
        for a in -r..=r {
            for b in a..=r {
                for c in b..=r {
                    let v = readings(m, &table, [a, b, c]);
                    write!(out, "phase {m} {a} {b} {c}").unwrap();
                    for item in v {
                        write!(out, " {item}").unwrap();
                    }
                    out.push('\n');
                }
            }
        }
    }
    print!("{out}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_support() {
        assert_eq!(grid(&[0]), 15);
        assert_eq!(grid(&[1]), 8);
        assert_eq!(grid(&[5]), 0);
        assert_eq!(grid(&[-6]), 30);
        assert_eq!(grid(&[-4, -4, -4]), 27);
    }

    #[test]
    fn one_mixed_triple_changes() {
        for p in [2, 3, 5] {
            assert_eq!(window(p, 2, [0, -1, -1]), 0);
            assert_eq!(window(p, 3, [0, -1, -1]), 1);
            assert_eq!(window(p, 4, [0, -1, -1]), 0);
            assert_eq!(window(p, 4, [-1, 0, -1]), 1);
            assert_eq!(window(p, 5, [-1, -1, 0]), 1);
            assert_eq!(window(p, 6, [-1, -1, -1]), 0);
        }
    }

    #[test]
    fn repeated_cuts_share_one_phase() {
        let t = census(6);
        let x = readings(6, &t, [-12, -6, -6]);
        assert_eq!(x, [576, 480, 480, 288, 288, 192, 32]);
        assert_eq!(readings(6, &t, [-24, 0, 0])[6], 0);
    }
}
