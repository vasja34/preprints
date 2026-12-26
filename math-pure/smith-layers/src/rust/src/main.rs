//! Exact integral checks for the weighted cut and the signed examples.
#![allow(clippy::needless_range_loop)]
use std::{fmt::Write, fs, path::Path};
fn smith(mut a: Vec<Vec<i128>>) -> Vec<i128> {
    let (rows, cols) = (a.len(), a[0].len());
    let mut result = Vec::new();
    for k in 0..rows.min(cols) {
        let mut found = None;
        'search: for i in k..rows {
            for j in k..cols {
                let val = a[i][j].abs();
                if val != 0 && found.is_none_or(|(v, _, _)| val < v) {
                    found = Some((val, i, j));
                }
                if val == 1 {
                    break 'search;
                }
            }
        }
        let Some((_, i, j)) = found else { break };
        a.swap(i, k);
        for row in &mut a {
            row.swap(j, k)
        }
        'pivot: loop {
            let pivot = a[k][k];
            for i in k + 1..rows {
                if a[i][k] == 0 {
                    continue;
                }
                let c = a[i][k] / pivot;
                for j in k..cols {
                    a[i][j] -= c * a[k][j]
                }
                if a[i][k] != 0 {
                    a.swap(i, k);
                    continue 'pivot;
                }
            }
            for j in k + 1..cols {
                if a[k][j] == 0 {
                    continue;
                }
                let c = a[k][j] / pivot;
                // The pivot column is now zero below the pivot.
                a[k][j] -= c * pivot;
                if a[k][j] != 0 {
                    for row in &mut a {
                        row.swap(j, k)
                    }
                    continue 'pivot;
                }
            }
            if pivot.abs() > 1 {
                for i in k + 1..rows {
                    if a[i][k + 1..].iter().any(|v| v % pivot != 0) {
                        for j in k..cols {
                            a[k][j] += a[i][j]
                        }
                        continue 'pivot;
                    }
                }
            }
            result.push(pivot.abs());
            break;
        }
    }
    result
}

fn bin(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    (1..=k).fold(1, |a, i| a * (n + 1 - i) as i128 / i as i128)
}

fn small(r: usize, f: &[Vec<i128>]) -> Vec<Vec<i128>> {
    let mut rows = vec![vec![]; f[1].len() + 1];
    for d in 1..r {
        for j in 0..d {
            let m = bin(2 * r - j, d - j);
            let n = bin(r - j, d - j);
            rows[0].push(if j == 0 { n } else { 0 });
            for (i, x) in f[d].iter().enumerate() {
                rows[i + 1].push(m * x - if j == 0 { 0 } else { n * f[j][i] });
            }
        }
    }
    rows
}
fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}
fn determinant(a: &[Vec<i128>], rows: usize, cols: usize) -> i128 {
    if rows == 0 {
        return 1;
    }
    let i = rows.trailing_zeros() as usize;
    let mut c = cols;
    let mut s = 0;
    let mut sign = 1;
    while c != 0 {
        let j = c.trailing_zeros() as usize;
        s += sign * a[i][j] * determinant(a, rows ^ (1 << i), cols ^ (1 << j));
        sign = -sign;
        c &= c - 1;
    }
    s
}
fn divisors(a: &[Vec<i128>]) -> Vec<i128> {
    let mut v = vec![0; a.len()];
    for rows in 1usize..1 << a.len() {
        for cols in 1usize..1 << a[0].len() {
            let k = rows.count_ones() as usize;
            if k == cols.count_ones() as usize {
                v[k - 1] = gcd(v[k - 1], determinant(a, rows, cols));
            }
        }
    }
    v
}
fn direct(r: usize, extra: usize) -> Vec<Vec<i128>> {
    let h = 1usize << (2 * r);
    let weight = |x: usize| (x % h).count_ones() as usize + r * (x / h);
    let keys: Vec<_> = (0..2 * h).filter(|&j| weight(j) <= r).collect();
    (0..2 * h)
        .filter(|&i| (r + 1..2 * r).contains(&weight(i)))
        .map(|i| {
            let mut row: Vec<_> = keys.iter().map(|&j| i128::from(i & j == j)).collect();
            if extra > 0 {
                // Count pairs of omitted light positions directly on rows avoiding H.
                let missing: Vec<_> = (0..2 * r).filter(|b| i & (1 << b) == 0).collect();
                let count = missing
                    .iter()
                    .map(|u| missing.iter().filter(|v| u < *v).count())
                    .sum::<usize>();
                let single = if i < h { count as i128 } else { 0 };
                row.push(single);
                if extra == 2 {
                    row.push(single);
                }
            }
            row
        })
        .collect()
}
fn omitted_pairs() {
    for r in 2usize..=5 {
        for extra in 0..=2 {
            let a = direct(r, extra);
            let shape = (a.len(), a[0].len());
            let full = smith(a);
            let f = (0..r)
                .map(|d| {
                    let mut v = vec![1, bin(2 * r - d - 1, r - 1)];
                    for _ in 0..extra {
                        v.push(bin(d, 2));
                    }
                    v
                })
                .collect::<Vec<_>>();
            let reduced = small(r, &f);
            let g = divisors(&reduced);
            if r == 5 && extra == 1 {
                for row in &reduced {
                    println!("{row:?}");
                }
                assert_eq!(g, [1, 5, 25, 2250]);
            }
            let factors = smith(reduced);
            let units = (1..r).map(|j| bin(2 * r, j)).sum::<i128>() + bin(2 * r, r - 1) - 1;
            let mut got = vec![1; units as usize];
            got.extend(&factors);
            assert_eq!(full, got);
            let mut acc = 1;
            for (i, x) in g.iter().enumerate() {
                acc *= factors.get(i).copied().unwrap_or(0);
                assert_eq!(acc, *x);
            }
            let nonunits: Vec<_> = full.iter().copied().filter(|&x| x > 1).collect();
            if extra == 0 {
                assert_eq!(
                    nonunits,
                    [vec![2], vec![3, 3], vec![2, 2, 2], vec![5, 5, 10]][r - 2]
                );
            }
            if r == 5 && extra > 0 {
                assert_eq!(nonunits, [5, 5, 90]);
            }
            println!(
                "r={r} added={extra} shape={shape:?} rank={} nonunits={nonunits:?} units_removed={units} divisors={g:?}",
                full.len()
            );
        }
    }
}

type Table = Vec<Vec<i128>>;
fn inverse(a: i128, q: i128) -> i128 {
    let (mut b, mut c, mut u, mut v) = (a, q, 1, 0);
    while c != 0 {
        let d = b / c;
        (b, c) = (c, b - d * c);
        (u, v) = (v, u - d * v);
    }
    assert_eq!(b, 1);
    u.rem_euclid(q)
}

/// Clear all units in the unprocessed rectangle over Z/q. The remaining
/// rectangle is divisible by p. The caller chooses whether to continue.
fn pivots(a: &mut Table, mut l: usize, p: i128, q: i128) -> usize {
    let n = a[0].len();
    while l < a.len().min(n) {
        let Some((i, j)) =
            (l..a.len()).find_map(|i| (l..n).find(|&j| a[i][j] % p != 0).map(|j| (i, j)))
        else {
            break;
        };
        a.swap(l, i);
        for row in &mut *a {
            row.swap(l, j);
        }
        let inv = inverse(a[l][l].rem_euclid(q), q);
        for z in &mut a[l][l..] {
            *z = (*z * inv).rem_euclid(q);
        }
        for i in l + 1..a.len() {
            let v = a[i][l].rem_euclid(q);
            if v == 0 {
                continue;
            }
            for j in l..n {
                a[i][j] = (a[i][j] - v * a[l][j]).rem_euclid(q);
            }
        }
        l += 1;
    }
    l
}

fn divide(a: &mut Table, start: usize, p: i128) {
    for row in &mut a[start..] {
        for x in &mut row[start..] {
            assert_eq!(*x % p, 0);
            *x /= p;
        }
    }
}

fn fixture(name: &str) -> String {
    fs::read_to_string(Path::new("../../tests/data").join(name)).unwrap()
}

fn compare(name: &str, body: String) {
    let input = fixture(name);
    let mut lines = input.lines();
    lines.next().unwrap();
    assert_eq!(lines.clone().count(), body.lines().count(), "{name}");
    for (i, (a, b)) in lines.zip(body.lines()).enumerate() {
        assert_eq!(a, b, "{name} row {}", i + 2);
    }
    println!("{} rows agree in {name}", body.lines().count());
}

fn dense() {
    let (mut d, mut lifts) = (String::new(), String::new());
    for r in 2..=5 {
        let a = direct(r, 0);
        let s = smith(a.clone());
        let rank = s.len();
        if r == 5 {
            assert_eq!(pivots(&mut a.clone(), 0, 1009, 1009), rank);
        }
        for p in [2, 3, 5, 7, 11, 13] {
            let mut b = a.clone();
            let u = pivots(&mut b, 0, p, p * p);
            divide(&mut b, u, p);
            let v = pivots(&mut b, u, p, p);
            assert_eq!(pivots(&mut a.clone(), 0, p, p), u);
            assert_eq!(u, s.iter().filter(|&&x| x % p != 0).count());
            assert_eq!(v, s.iter().filter(|&&x| x % (p * p) != 0).count());
            let len: i128 = s.iter().map(|&x| valuation(x, p)).sum();
            let idx: i128 = s.iter().product();
            let (old_l, old_d) = if r == 5 { (-1, -1) } else { (len, idx) };
            writeln!(
                d,
                "{r},{},{},{rank},{p},{u},{},{old_l},{old_d}",
                a.len(),
                a[0].len(),
                rank - u
            )
            .unwrap();
            writeln!(lifts, "{r},{p},{u},{},{v}", v - u).unwrap();
            println!("dense r={r} p={p} rank={rank} residue={u} length={len} index={idx}");
        }
    }
    compare("dense.csv", d);
    compare("lift.csv", lifts);
}

fn valuation(mut x: i128, p: i128) -> i128 {
    assert!(x > 0);
    let mut e = 0;
    while x % p == 0 {
        x /= p;
        e += 1
    }
    e
}

/// Base 10^9 naturals for shape counts. Only addition and subtraction are needed.
#[derive(Clone, Default)]
struct Count(Vec<i64>);
impl Count {
    fn adjust(&mut self, b: &Self, sign: i64) {
        const BASE: i64 = 1_000_000_000;
        let mut carry = 0;
        self.0.resize(self.0.len().max(b.0.len()), 0);
        for (j, x) in self.0.iter_mut().enumerate() {
            let z = *x + carry + sign * b.0.get(j).copied().unwrap_or(0);
            *x = z.rem_euclid(BASE);
            carry = z.div_euclid(BASE);
        }
        assert!(carry >= 0);
        if carry > 0 {
            self.0.push(carry)
        }
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }
}
impl std::fmt::Display for Count {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut it = self.0.iter().rev();
        write!(f, "{}", it.next().unwrap_or(&0))?;
        for x in it {
            write!(f, "{x:09}")?
        }
        Ok(())
    }
}
fn counts(r: usize, rank: usize) -> String {
    let mut row = vec![Count::default(); 2 * r + 1];
    let one = Count(vec![1]);
    row[0] = one.clone();
    for i in 1..=2 * r {
        for j in (1..=i).rev() {
            let v = row[j - 1].clone();
            row[j].adjust(&v, 1);
        }
    }
    let mut ambient = Count::default();
    for x in &row {
        ambient.adjust(x, 1);
        ambient.adjust(x, 1);
    }
    let mut step = Count(vec![2]);
    for x in &row[1..=r] {
        step.adjust(x, 1);
    }
    let mut h = step.clone();
    h.adjust(&row[r], -1);
    h.adjust(&row[r - 1], 1);
    h.adjust(&Count(vec![3 - rank as i64]), -1);
    let mut rel = step.clone();
    rel.adjust(&h, -1);
    format!("{ambient},{step},{h},{rel}")
}

/// The three columns a1 and b for h=1,2 and k=1 have determinant D.
/// At each p|D, start with the maximum possible exponents and peel off
/// all newly visible pivots. This route never assumes the classification.
fn local_smith(a: &Table, mut bound: i128) -> Vec<i128> {
    let mut out = vec![1; 3];
    let mut p = 2;
    while bound > 1 {
        if p * p > bound {
            p = bound;
        }
        if bound % p == 0 {
            let mut q = 1;
            while bound % p == 0 {
                bound /= p;
                q *= p;
            }
            let mut b = a.clone();
            let mut l = 0;
            while q > 1 {
                l = pivots(&mut b, l, p, q);
                for x in &mut out[l..] {
                    *x *= p;
                }
                divide(&mut b, l, p);
                q /= p;
            }
        }
        p += 1;
    }
    out
}

fn core() {
    let mut body = String::new();
    for r in 2..=128usize {
        let bound = if r < 4 {
            100000
        } else {
            (r * r) as i128 * bin(r, 2)
        };
        let mut b = vec![vec![0; 2 * r + 1]; 2 * r + 1];
        for i in 0..=2 * r {
            b[i][0] = 1;
            for j in 1..=i {
                b[i][j] = (b[i - 1][j] + b[i - 1][j - 1]) % bound;
            }
        }
        let mut a = vec![vec![]; 3];
        let (mut g, mut inner) = (0, 0);
        for d in 1..r {
            g = gcd(g, b[r][d]);
            if d >= 2 && d + 2 <= r {
                inner = gcd(inner, b[r][d]);
            }
            for j in 0..d {
                let m = b[2 * r - j][d - j];
                let h = if j > 0 { b[r - j][d - j] } else { 0 };
                a[0].push(if j > 0 { 0 } else { b[r][d] });
                a[1].push(m - h);
                a[2].push(m * b[2 * r - d - 1][r - 1] - h * b[2 * r - j - 1][r - 1]);
            }
        }
        let cols = a[0].len();
        let mut s = if r < 4 {
            smith(a)
        } else {
            local_smith(&a, bound)
        };
        let rank = s.len();
        let delta: i128 = s.iter().product();
        let size = counts(r, rank);
        s.resize(3, 0);
        writeln!(
            body,
            "{r},{cols},{g},{inner},{rank},{},{},{},{delta},{size}",
            s[0], s[1], s[2]
        )
        .unwrap();
    }
    compare("core.csv", body);
}

/// Independent of the row reduction, accumulate determinants by expanding
/// in the lowest selected column. At most 6! terms contribute to a minor.
fn signed() {
    let cuts = [
        [1, 0, 0],
        [0, 1, 0],
        [0, 0, 1],
        [-1, -1, -1],
        [1, 1, 0],
        [1, 0, 1],
        [0, 1, 1],
    ];
    let signs = [[0, 0], [1, 0], [0, 1], [1, 1], [1, -1]];
    let mut sets = [const { Vec::new() }; 7];
    for mask in 1usize..64 {
        sets[mask.count_ones() as usize].push(mask);
    }
    let mut minors = [[0i128; 64]; 128];
    minors[0][0] = 1;
    let mut body = String::new();
    let mut total = 0;
    for code in 0..78125 {
        let mut c = code;
        let mut active = 0usize;
        let mut a = vec![vec![0; 7]; 6];
        for j in 0..7 {
            if c % 5 != 0 {
                active |= 1 << j;
            }
            for i in 0..6 {
                a[i][j] = cuts[j][i % 3] * signs[c % 5][i / 3];
            }
            c /= 5;
        }
        let mut div = [0; 7];
        div[0] = 1;
        for mask in 1usize..127 {
            if mask & !active != 0 {
                continue;
            }
            let k = mask.count_ones() as usize;
            let j = mask.trailing_zeros() as usize;
            for &row in &sets[k] {
                let (mut t, mut sg, mut v) = (row, 1, 0);
                while t != 0 {
                    let i = t.trailing_zeros() as usize;
                    v += sg * a[i][j] * minors[mask & (mask - 1)][row ^ (1 << i)];
                    sg = -sg;
                    t &= t - 1;
                }
                minors[mask][row] = v;
                div[k] = gcd(div[k], v);
            }
        }
        let mut s = smith(a);
        let rank = s.len();
        let mut prod = 1;
        for (i, &q) in s.iter().enumerate() {
            prod *= q;
            assert_eq!(prod, div[i + 1]);
        }
        assert!(div[rank + 1..].iter().all(|&v| v == 0));
        let n = active.count_ones();
        total += 1 << n;
        write!(body, "{code},{n},{},{rank},{prod}", 1 << n).unwrap();
        s.resize(6, 0);
        for x in &s {
            write!(body, ",{x}").unwrap();
        }
        for p in [2, 3] {
            write!(body, ",{}", s.iter().filter(|&&x| x % p != 0).count()).unwrap();
        }
        body.push('\n');
    }
    assert_eq!(total, 4782969);
    compare("signed.csv", body);
}
fn pins() {
    let rows = fixture("pins.csv");
    for line in rows.lines().skip(1) {
        let x: Vec<_> = line.split(',').collect();
        let n = |j: usize| x[j].parse::<i128>().unwrap();
        let m = n(4);
        let mut idx = m.pow(n(7) as u32);
        for q in x[8].split('*') {
            idx *= gcd(m, q.parse().unwrap());
        }
        assert_eq!(n(5) - n(6), n(7));
        assert_eq!(idx, n(12));
        assert_eq!(n(10) * idx, n(11));
    }
    assert_eq!(rows.lines().count(), 25);
    println!("24 pin index ratios agree");
}
fn family() {
    let base = direct(5, 1);
    for t in [1, 3, 9, 27, 81] {
        let mut a = base.clone();
        for row in &mut a {
            row[639] = 1 - row[638] + t * row[639];
        }
        let s = smith(a);
        assert_eq!(s.len(), 598);
        assert_eq!(&s[595..], &[5, 5, 90 * t]);
        println!(
            "primitive column t={t} index={}",
            s.iter().product::<i128>()
        );
    }
}
fn main() {
    dense();
    omitted_pairs();
    family();
    core();
    pins();
    graphs();
    signed();
}

#[test]
fn delayed_lift() {
    let mut a = vec![vec![1, 0, 0], vec![0, 3, 0], vec![0, 0, 9]];
    let k = pivots(&mut a, 0, 3, 9);
    assert_eq!(k, 1);
    divide(&mut a, k, 3);
    assert_eq!(pivots(&mut a, k, 3, 3), 2);
}
#[test]
fn coprime_diagonal() {
    assert_eq!(smith(vec![vec![2, 0], vec![0, 3]]), [1, 6]);
}
#[test]
fn duplicate_column() {
    assert_eq!(smith(direct(3, 1)), smith(direct(3, 2)));
}

/// Rebuild a small complete presentation with T cyclic of order q.
/// Vertex numbers are X_i=3i, Y_i=3i+1 and W_i=3i-1 (i>0).
fn graph_index(q: i128, m: usize, last: bool) -> (usize, i128) {
    let a = [[1, 0, 0], [0, 1, 0]];
    let b = [[1, 0, 0], [0, 0, 1]];
    let c = [[1, q, 0], [0, 1, 1]];
    let mut edges = Vec::new();
    let mut add = |i: usize, j: Option<usize>, space: [[i128; 3]; 2]| {
        for row in space {
            let mut e = vec![0; 3 * (3 * m - 1)];
            for h in 0..3 {
                e[3 * i + h] += row[h];
                if let Some(t) = j {
                    e[3 * t + h] -= row[h];
                }
            }
            edges.push(e);
        }
    };
    for i in 0..m {
        add(3 * i, None, b);
        add(3 * i + 1, None, a);
        add(3 * i, Some(3 * i + 1), c);
        if i > 0 {
            add(3 * i - 1, Some(3 * i - 3), a);
            add(3 * i - 1, Some(1), b);
            add(3 * i - 1, Some(3 * i), c);
        }
    }
    add(if last { 3 * m - 3 } else { 0 }, None, a);
    let s = smith(edges);
    (s.len(), s.iter().product())
}
fn graphs() {
    for q in [2, 3, 6, 9, 10, 25] {
        for m in [2, 3, 4, 7, 9] {
            let (rank, i) = graph_index(q, m, false);
            assert_eq!(graph_index(q, m, true), (rank, i * gcd(q, m as i128)));
        }
    }
    println!("30 pairs of complete pinned presentations agree");
}
