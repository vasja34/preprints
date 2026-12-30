//! All unordered binary tables in rooted discovery order, then exact orbit representatives.
use std::collections::BTreeSet;
type Tab = [(usize, usize); 9];
type Mat = [[i64; 9]; 9];
#[derive(Default)]
struct Run {
    stats: [u64; 7],
    keep: BTreeSet<Tab>,
}
#[allow(clippy::needless_range_loop)]
fn canon(t: &Tab, n: usize) -> Tab {
    fn rec(t: &Tab, n: usize, i: usize, s: &mut Vec<usize>, a: &mut Tab, best: &mut Tab) {
        if i == n {
            if *a < *best {
                *best = *a;
            }
            return;
        }
        let (x, y) = t[s[i]];
        let l = s.len();
        let unknown = x != y && !s.contains(&x) && !s.contains(&y);
        for rev in 0..=usize::from(unknown) {
            for w in if rev == 0 { [x, y] } else { [y, x] } {
                if !s.contains(&w) {
                    s.push(w)
                }
            }
            let f = |z| s.iter().position(|&b| b == z).unwrap();
            let (p, q) = (f(x), f(y));
            a[i] = (p.min(q), p.max(q));
            if a[..=i] <= best[..=i] {
                rec(t, n, i + 1, s, a, best)
            }
            s.truncate(l);
        }
    }
    let mut best = *t;
    for i in 0..n {
        rec(t, n, 0, &mut vec![i], &mut [(0, 0); 9], &mut best);
    }
    best
}
#[allow(clippy::needless_range_loop)]
fn rank(mut b: Mat, n: usize) -> usize {
    let mut r = 0;
    for j in 0..n {
        if let Some(i) = (r..n).find(|&a| b[a][j] != 0) {
            b.swap(i, r);
            for k in r + 1..n {
                let v = b[k][j];
                if v == 0 {
                    continue;
                }
                for l in j..n {
                    b[k][l] = (b[k][l] * b[r][j] - v * b[r][l]) % 127
                }
            }
            r += 1;
        }
    }
    r
}
fn leaf(t: &Tab, n: usize, r: &mut Run) {
    r.stats[0] += 1;
    let mut back = 1usize;
    loop {
        let old = back;
        for (i, &(a, b)) in t[..n].iter().enumerate() {
            if back & ((1 << a) | (1 << b)) != 0 {
                back |= 1 << i
            }
        }
        if old == back {
            break;
        }
    }
    if back != (1 << n) - 1 {
        return;
    }
    r.stats[1] += 1;
    let mut b = [[0i64; 9]; 9];
    for (i, &(x, y)) in t[..n].iter().enumerate() {
        b[i][i] = 1;
        b[i][x] -= 1;
        b[i][y] -= 1;
    }
    if rank(b, n) + 2 != n {
        return;
    }
    r.stats[4] += 1;
    r.keep.insert(canon(t, n));
}
fn rec(t: &mut Tab, n: usize, i: usize, j: usize, incoming: usize, r: &mut Run) {
    if j <= i && i < n {
        return;
    }
    if (incoming.count_ones() as usize) + 2 * (n - i) < n {
        return;
    }
    if i == n {
        if j == n {
            leaf(t, n, r)
        }
        return;
    }
    let cap = j.min(n - 1);
    for a in 0..=cap {
        for b in a..=cap {
            t[i] = (a, b);
            rec(t, n, i + 1, j.max(b + 1), incoming | (1 << a) | (1 << b), r);
        }
    }
    if j + 1 < n {
        t[i] = (j, j + 1);
        rec(t, n, i + 1, j + 2, incoming | (3 << j), r);
    }
}

fn main() {
    for n in 1..=6 {
        let mut r = Run::default();
        rec(&mut [(0, 0); 9], n, 0, 1, 0, &mut r);
        for t in r.keep {
            let row = t[..n]
                .iter()
                .map(|(x, y)| format!("{x}{y}"))
                .collect::<Vec<_>>()
                .join(" ");
            println!("{row}");
        }
    }
}
