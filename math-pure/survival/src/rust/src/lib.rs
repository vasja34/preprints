//! Independent length formulas, a matching calculation and a signed-sum recurrence.
//! Observations are exact integers. Mixed blocks use four parts, doubled error
//! units allow halves without a rounding convention.

use std::collections::BTreeMap;
use std::fmt::Write;

fn entry(label: &str, values: &[i64]) -> String {
    let mut row = label.to_string();
    for v in values {
        write!(row, ",{v}").unwrap();
    }
    row
}

fn shifted(h: i64, d: i64, k: i64) -> i64 {
    (k - d).clamp(0, h)
}

fn block_records(rows: &mut Vec<String>) {
    for (p, top) in [(2, 5), (3, 3), (5, 2)] {
        for h in 1..=top {
            for t in 0..=h {
                for paired in [true, false] {
                    for part in 0..=4 {
                        for k in 1..=2 * h + 1 {
                            let m = k.min(h);
                            let (size, new, first, last, room, step) = if paired {
                                let short = i64::from(t < k && k <= t + h);
                                let long = i64::from(h < k && k <= 2 * h);
                                (
                                    k.min(t + h) + k.min(2 * h),
                                    k.min(t) + m,
                                    shifted(h, t, k),
                                    shifted(h, h, k),
                                    short + long,
                                    (4 - part) * short + part * long,
                                )
                            } else {
                                (
                                    m,
                                    0,
                                    0,
                                    (m - t).max(0),
                                    i64::from(k <= h),
                                    part * i64::from(t < k && k <= h),
                                )
                            };
                            let old = (4 - part) * first + part * last;
                            let guess = 4 * room;
                            let e = (2 * step - guess).abs();
                            let name = if paired { "pair" } else { "line" };
                            rows.push(entry(
                                name,
                                &[
                                    p,
                                    h,
                                    t,
                                    part,
                                    k,
                                    m,
                                    2 * m,
                                    size,
                                    m,
                                    m,
                                    new,
                                    m,
                                    size - new,
                                    first,
                                    last,
                                    old,
                                    step,
                                    guess,
                                    e,
                                ],
                            ));
                        }
                    }
                }
            }
        }
    }
}

/// Cyclic arrows have slopes with valuations t and u. The missing composite
/// starts at height min(t+u,c). Closed sums below count integer layer ranges.
fn chain_record(a: i64, b: i64, c: i64, t: i64, u: i64) -> [i64; 10] {
    let price = a + t + u;
    let through = c - u;
    let start = (t + u).min(c);
    let old = c - start;
    let lower = (a + c - price).max(0);
    let upper = a.min(c);
    // Error of the half envelope. Every accessible coordinate costs one half.
    let first = through;
    // Clipping the second estimate to the envelope starts it after max(t,u).
    let alternative = t.max(u).min(c);
    let second = 2 * (start - alternative);
    let use_second = i64::from(through > 2 * (u + b - through));
    [
        price, t, u, through, old, lower, upper, first, second, use_second,
    ]
}

fn chain_records(rows: &mut Vec<String>) {
    for a in 0_i64..=4 {
        for b in 0_i64..=4 {
            for c in 0_i64..=4 {
                for t in 0..=b {
                    for u in 0..=c {
                        if t + a < b || u + b < c {
                            continue;
                        }
                        let mut v = vec![a, b, c, t, u];
                        v.extend(chain_record(a, b, c, t, u));
                        rows.push(entry("chain", &v));
                    }
                }
            }
        }
    }
}

/// Minimum-cost square assignment with infeasible positions penalized.
/// This is the dual-potential algorithm, independent of the Python flow graph.
fn assignment(matrix: &[Vec<i64>]) -> i64 {
    let n = matrix.len();
    let mut row_dual = vec![0; n + 1];
    let mut col_dual = vec![0; n + 1];
    let mut paired = vec![0_usize; n + 1];
    let mut way = vec![0_usize; n + 1];
    let inf = i64::MAX / 8;
    for i in 1..=n {
        paired[0] = i;
        let mut j = 0;
        let mut seen = vec![false; n + 1];
        let mut slack = vec![inf; n + 1];
        loop {
            seen[j] = true;
            let row = paired[j];
            let (mut next, mut step) = (0, inf);
            for k in 1..=n {
                if seen[k] {
                    continue;
                }
                let delta = matrix[row - 1][k - 1] - row_dual[row] - col_dual[k];
                if delta < slack[k] {
                    slack[k] = delta;
                    way[k] = j;
                }
                if slack[k] < step {
                    step = slack[k];
                    next = k;
                }
            }
            for k in 0..=n {
                if seen[k] {
                    row_dual[paired[k]] += step;
                    col_dual[k] -= step;
                } else {
                    slack[k] -= step;
                }
            }
            j = next;
            if paired[j] == 0 {
                break;
            }
        }
        while j != 0 {
            let k = way[j];
            paired[j] = paired[k];
            j = k;
        }
    }
    let mut check = 0;
    for k in 1..=n {
        let c = matrix[paired[k] - 1][k - 1];
        assert!(c < 1_000_000, "No allowed assignment");
        check += c;
    }
    assert_eq!(check, -col_dual[0]);
    check
}

fn extend(target: &mut Vec<usize>, value: usize, amount: i64) {
    target.extend(std::iter::repeat_n(value, usize::try_from(amount).unwrap()));
}

fn weight(n: i64) -> Option<i64> {
    if n == 0 {
        None
    } else {
        Some(i64::from(n.unsigned_abs().ilog2()) + i64::from(!n.unsigned_abs().is_power_of_two()))
    }
}

/// Eliminate both the forced auxiliary entries and all four public columns.
/// The remaining variables are ordered as x,y and triples (x_j,y_j,b_j).
/// The rows are principal 3,4 and the second member of each auxiliary pair.
fn priced(h: i64, t: i64, d: i64, part: i64, pair: bool) -> [i64; 3] {
    let scale = 2 * d * (d - 1);
    let w = scale / d;
    let q = 1_i64 << h;
    let slope = 1_i64 << t;
    let mut pieces = vec![(w, w * part / 2)];
    if pair {
        pieces.push((scale / (d - 1), d * (2 - part)));
    }
    let n = 2 + 3 * pieces.len();
    let mut graph = vec![vec![0_i64; n]; n];
    let mut supply = Vec::new();
    let mut demand = Vec::new();
    // The first two principal rows each consume w units of their root on pairs.
    let reserved = if pair { w } else { 0 };
    extend(&mut supply, 0, scale - reserved);
    extend(&mut supply, 1, scale - reserved);
    extend(&mut demand, 0, scale - 2 * reserved);
    extend(&mut demand, 1, scale);
    graph[0][0] = -1;
    graph[1][1] = -1;
    let mut upper = 0;
    for (j, &(outer, inner)) in pieces.iter().enumerate() {
        let a = 2 + 3 * j;
        let b = a + 1;
        let v = a + 2;
        for z in 0..=1 {
            extend(&mut supply, a + z, outer);
            extend(&mut demand, a + z, outer);
            graph[a + z][z] = 1;
            for k in 0..=j {
                graph[a + z][2 + 3 * k + z] = -1;
            }
        }
        extend(&mut supply, v, inner);
        extend(&mut demand, v, inner);
        graph[v][v] = -1;
        graph[v][a + j] = q;
        if pair {
            // The two active columns alternate between the roots.
            graph[0][a] = 1;
            graph[1][b] = 1;
            graph[0][a + j] -= q;
            graph[1][a + j] -= q * slope;
            graph[1][v] = slope - q;
            upper += outer * (h + t) + inner * h;
        } else {
            graph[0][a] = 1 - q;
            graph[1][b] = 1 - q;
            graph[1][v] = -slope;
            upper += 2 * outer * h + inner * t;
        }
    }
    assert_eq!(supply.len(), demand.len());
    let matrix: Vec<Vec<i64>> = demand
        .iter()
        .map(|&r| {
            supply
                .iter()
                .map(|&c| weight(graph[r][c]).map_or(1_000_000, |v| -v))
                .collect()
        })
        .collect();
    let max_weight = -assignment(&matrix);
    assert!(max_weight <= upper);
    [scale, max_weight, upper]
}

fn price_records(rows: &mut Vec<String>) {
    for h in 2..=5 {
        for t in 0..h {
            for d in 3..=5 {
                for part in 0..=2 {
                    for pair in [true, false] {
                        let mut v = vec![i64::from(pair), h, t, d, part];
                        v.extend(priced(h, t, d, part, pair));
                        rows.push(entry("price", &v));
                    }
                }
            }
        }
    }
}

/// Coefficients in the product of the Laurent polynomials x^v + x^(-v).
fn moments(n: i64, ones: i64, twos: i64) -> [i64; 3] {
    let mut counts = BTreeMap::from([(0_i64, 1_i64)]);
    for j in 0..n {
        let v = if j < twos {
            2
        } else if j < twos + ones {
            1
        } else {
            0
        };
        let mut new = BTreeMap::new();
        for (s, c) in counts {
            *new.entry(s + v).or_insert(0) += c;
            *new.entry(s - v).or_insert(0) += c;
        }
        counts = new;
    }
    let mut answer = [0; 3];
    for (v, count) in counts {
        answer[0] += v.abs() * count;
        answer[1] += v.pow(2) * count;
        answer[2] += v.pow(4) * count;
    }
    answer
}

/// Two channels with the same retained fraction, computed in integer units.
fn rational(row: &mut Vec<i64>, a: i64, b: i64) {
    assert!(0 <= a && a <= b && b > 0);
    let (mut x, mut y) = (a, b);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    row.extend([a / x, b / x]);
}

fn probe_record(h: i64, t: i64, k: i64) -> Vec<i64> {
    let mut row = vec![h, t, k];
    let e = shifted(h, t, k);
    let l = shifted(h, h, k);
    let keep = h * (e - l);
    let den = k * (h - t);
    for (base, scale) in [(0, 4), (32, 64)] {
        rational(&mut row, base * k + e, scale * k);
        rational(&mut row, base * k + l, scale * k);
        rational(&mut row, keep, den);
        let yes = base * (den - keep) + l * (h - t);
        assert!(yes <= scale * (den - keep));
        rational(&mut row, yes, scale * den);
    }
    row
}

/// Subtract successive columns at increasing heights and multiply the pivots.
fn height_determinant(t: i64, mask: i64) -> i64 {
    let mut last = None;
    let mut det = 1;
    for h in t + 1..=8 {
        if mask & (1 << (h - t - 1)) == 0 {
            continue;
        }
        let before = last.map_or(0, |r| shifted(r, t, h) - shifted(r, r, h));
        assert!(h - t > before);
        det *= h - t - before;
        last = Some(h);
    }
    det
}

/// Prefix threshold with weights a/72 and 9/72, for two separated heights.
fn settings(h: i64, big: i64, t: i64, a: i64, graph: i64) -> Vec<i64> {
    let mut out = vec![h];
    if t > 0 {
        out.push(h + t);
    }
    let threshold = if graph == 1 { 8 } else { 1 };
    if t == 0 || a * h > 72 * t * threshold {
        out.push(2 * h);
    }
    out.push(big);
    out
}

pub fn controls() -> Vec<String> {
    let mut rows = Vec::new();
    block_records(&mut rows);
    chain_records(&mut rows);
    price_records(&mut rows);
    for n in 1..=7 {
        for a in 0..=n {
            for b in 0..=n - a {
                let mut v = vec![n, a, b];
                v.extend(moments(n, a, b));
                rows.push(entry("signs", &v));
            }
        }
    }
    for h in 1..=8 {
        for t in 0..h {
            for k in 1..=2 * h {
                rows.push(entry("probe", &probe_record(h, t, k)));
            }
        }
    }
    for t in 0..8 {
        for mask in 1..(1 << (8 - t)) {
            rows.push(entry("heights", &[t, mask, height_determinant(t, mask)]));
        }
    }
    for h in [3, 6, 12, 18, 36, 40] {
        let big = 2 * h + 8;
        for t in 0..3 {
            for a in 1..=24 {
                for graph in [0, 1] {
                    let depths = settings(h, big, t, a, graph);
                    let mut row = vec![h, big, t, a, graph, depths.len() as i64];
                    row.extend(depths);
                    rows.push(entry("depths", &row));
                }
            }
        }
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn two_dials() {
        let a: Vec<_> = (1..=6).map(|k| shifted(3, 1, k)).collect();
        let b: Vec<_> = (1..=6).map(|k| shifted(3, 3, k)).collect();
        assert_eq!(a, [0, 1, 2, 3, 3, 3]);
        assert_eq!(b, [0, 0, 0, 1, 2, 3]);
    }
    #[test]
    fn two_estimates() {
        assert_eq!(chain_record(3, 3, 3, 0, 0), [3, 0, 0, 3, 3, 3, 3, 3, 0, 1]);
        assert_eq!(chain_record(3, 3, 3, 1, 2)[4], 0);
    }
    #[test]
    fn reversed_assignment() {
        assert_eq!(assignment(&[vec![-4, -3], vec![-3, 0]]), -6);
        assert_eq!(priced(3, 1, 4, 1, true), [24, 70, 77]);
    }
    #[test]
    fn cancellations() {
        assert_eq!(moments(2, 2, 0), [4, 8, 32]);
    }
    #[test]
    fn art_of_waiting() {
        let best = probe_record(3, 1, 3);
        assert_eq!(&best[3..11], &[1, 6, 0, 1, 1, 1, 0, 1]);
        assert_eq!(&best[11..15], &[49, 96, 1, 2]);
        let first = probe_record(3, 1, 2);
        assert_eq!(&first[3..9], &[1, 8, 0, 1, 3, 4]);
    }
    #[test]
    fn two_heights() {
        assert_eq!(height_determinant(1, 10), 6);
        assert_eq!(height_determinant(0, 1), 1);
    }
    #[test]
    fn settings_at_equality() {
        assert_eq!(settings(36, 80, 1, 2, 0), [36, 37, 80]);
        assert_eq!(settings(36, 80, 1, 3, 0), [36, 37, 72, 80]);
        assert_eq!(settings(36, 80, 1, 16, 1), [36, 37, 80]);
        assert_eq!(settings(36, 80, 1, 17, 1), [36, 37, 72, 80]);
    }
    #[test]
    fn record_count() {
        assert_eq!(controls().len(), 5116);
    }
}
