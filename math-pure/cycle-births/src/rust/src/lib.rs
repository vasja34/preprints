//! Independent counts in residue classes and explicit elimination of the graph equations.
use std::collections::BTreeSet;
use std::fmt::Write;

fn length(mut size: usize, p: usize) -> i64 {
    let mut n = 0;
    while size > 1 {
        assert!(size.is_multiple_of(p));
        size /= p;
        n += 1;
    }
    n
}

fn images([a, b, e, r, s]: [i64; 5], p: i64, k: u32) -> [i64; 3] {
    let q = p.pow(k);
    let pairs = || (0..q).flat_map(move |x| (0..q).map(move |y| (x, y)));
    let old: BTreeSet<_> = (0..q).filter(|x| a * x % q == 0).map(|x| (x, 0)).collect();
    let now = pairs().filter(|(x, y)| (a * x + b * y) % q == 0).count();
    let early: BTreeSet<_> = (0..q).map(|x| (e * x).rem_euclid(q)).collect();
    let boundaries: BTreeSet<_> = pairs()
        .map(|(x, y)| ((e * x + r * y).rem_euclid(q), (s * y).rem_euclid(q)))
        .collect();
    let overlap = old.intersection(&boundaries).count();
    [
        old.len() / early.len(),
        old.len() / overlap,
        now / boundaries.len(),
    ]
    .map(|c| length(c, p as usize))
}

fn small_tables(out: &mut Vec<String>) {
    for mut z in 0..3125 {
        let mut data = [0_i64; 5];
        for c in data.iter_mut().rev() {
            *c = z % 5 - 2;
            z /= 5;
        }
        let [a, b, e, r, s] = data;
        if a * e != 0 || a * r + b * s != 0 {
            continue;
        }
        // Every nonzero minor here has absolute value at most four.
        let base = images(data, 11, 1);
        for (p, k) in [(2, 1), (2, 2), (2, 3), (3, 1), (5, 1), (7, 1)] {
            let current = images(data, p, k);
            let former = images(data, p, k - 1);
            let [l, x, y] = current;
            let [a1, m, a2]: [i64; 3] = std::array::from_fn(|i| current[i] - former[i] - base[i]);
            let cost = 5 * a1 + 2 * a2 + 4 * (-m).max(0);
            out.push(format!(
                "table {a} {b} {e} {r} {s} {p} {k} {l} {x} {y} {a1} {m} {a2} {cost}"
            ));
        }
    }
}

fn image_len(f: i64, p: i64, k: u32) -> i64 {
    let q = p.pow(k);
    let values: BTreeSet<_> = (0..q).map(|x| f * x % q).collect();
    length(values.len(), p as usize)
}

fn time_tests(out: &mut Vec<String>) {
    for p in [2, 3, 5, 7] {
        let middle = |k| image_len(1, p, k) - 2 * image_len(p, p, k) + image_len(p * p, p, k);
        let diff = middle(2) - middle(1);
        out.push(format!("middle {p} {diff}"));
    }
    for m in [1, 6, 12, 18, 20] {
        for p in [2, 3, 5] {
            for k in 1..=5 {
                let r = image_len(m, p, k);
                let good = 2 * (2 * i64::from(k) - r) + r;
                out.push(format!("flash {m} {p} {k} {r} {good} {}", 8 * k));
            }
        }
    }
    for h in 1..=6 {
        for k in 1..=6 {
            let block = |a| 2 * i64::from(k) + image_len(2_i64.pow(a), 2, k);
            let x = block(h - 1) + block(h + 1);
            let y = block(h) * 2;
            out.push(format!("hidden {h} {k} {x} {y} {}", x - y));
        }
    }
    for mut n in 0..243 {
        let mut data = [0_i32; 8];
        for x in data[1..6].iter_mut().rev() {
            *x = n % 3 - 1;
            n /= 3;
        }
        let mut txt = String::from("inverse");
        for f in &data[1..6] {
            write!(txt, " {f}").unwrap();
        }
        let slopes: Vec<_> = data.windows(2).map(|w| w[1] - w[0]).collect();
        let mut cost = 0;
        for sign in [-1, 1] {
            let mut amount = 0;
            for (j, s) in slopes.windows(2).enumerate() {
                let count = (sign * (s[0] - s[1])).max(0);
                amount += count * (j as i32 + 1);
                write!(txt, " {count}").unwrap();
            }
            if sign == -1 {
                cost = amount;
            } else {
                assert_eq!(amount, cost);
            }
        }
        out.push(format!("{txt} {cost}"));
    }
}

fn graph_controls(out: &mut Vec<String>) {
    // Count the mod-four kernel of the vertex equations. Root 0 is suppressed.
    for changed in [0, 1] {
        let count = (0..4096)
            .filter(|&n| {
                let [x, y, z]: [i32; 3] = std::array::from_fn(|i| (n >> (4 * i)) & 15);
                let u = |t: i32| t % 4;
                let v = |t: i32| t / 4;
                let d = |t: i32| (u(t) + v(t)) % 4;
                u(x) == 0
                    && u(y) == u(z)
                    && v(y) == 0
                    && v(x) == v(z)
                    && d(z) == 0
                    && if changed == 0 {
                        d(x) == d(y)
                    } else {
                        u(x) == u(y)
                    }
            })
            .count();
        out.push(format!("graph {changed} {count}"));
    }
    for n in 2_u64..=50 {
        let mut transferred = 1;
        let mut equations = 2;
        for k in (0..n.ilog2()).rev() {
            let copied = transferred;
            transferred += copied;
            equations += 6;
            if n & (1 << k) != 0 {
                transferred += 1;
                equations += 4;
            }
        }
        out.push(format!("digits {n} {equations} {transferred}"));
    }
}

fn exponent(j: u32, m: u32, mask: u32) -> u32 {
    let a = mask.trailing_ones();
    if a == 0 || a > j { 0 } else { m.pow(a - 1) }
}

fn orders(out: &mut Vec<String>) {
    for l in 1..=6 {
        for m in [2_u32, 3] {
            let slots = 1 << (l + 1);
            for r in 0..slots {
                out.push(format!("projection {l} {m} {r} {}", exponent(l, m, r)));
            }
            let den = m.pow(l - 1);
            // At each stage choose any submask of the one still retained.
            let mut best = vec![0; slots as usize];
            for j in (1..=l).rev() {
                let mut next = vec![0; slots as usize];
                let ticks = if j == l {
                    1
                } else {
                    m.pow(l - j - 1) * (m - 1)
                };
                for r in 0..slots {
                    let mut s = r;
                    loop {
                        let v = exponent(j, m, s) * ticks + best[s as usize];
                        next[r as usize] = next[r as usize].max(v);
                        if s == 0 {
                            break;
                        }
                        s = (s - 1) & r;
                    }
                }
                best = next;
            }
            let bound = den + (l - 1) * den / m * (m - 1);
            out.push(format!(
                "order {l} {m} {den} {} {bound}",
                best[slots as usize - 1]
            ));
        }
    }
}

pub fn controls() -> Vec<String> {
    let mut rows = Vec::new();
    small_tables(&mut rows);
    time_tests(&mut rows);
    graph_controls(&mut rows);
    orders(&mut rows);
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn one_class_is_replaced() {
        assert_eq!(images([0, 0, 0, 1, 12], 2, 2), [2, 0, 2]);
        assert_eq!(images([0, 0, 0, 1, 12], 2, 3), [3, 1, 3]);
    }
    #[test]
    fn mask_requires_prefix() {
        assert_eq!(exponent(2, 2, 3), 2);
        assert_eq!(exponent(2, 2, 5), 1);
        assert_eq!(exponent(2, 2, 7), 0);
    }
    #[test]
    fn altered_labels() {
        let mut lines = Vec::new();
        graph_controls(&mut lines);
        assert_eq!(&lines[..2], ["graph 0 2", "graph 1 1"]);
    }
    #[test]
    fn isolated_depth() {
        let mut answers = Vec::new();
        time_tests(&mut answers);
        assert!(!answers.iter().any(|s| s == "hidden 3 3 14 12 2"));
        assert!(answers.iter().any(|s| s == "hidden 3 3 13 12 1"));
    }
}
