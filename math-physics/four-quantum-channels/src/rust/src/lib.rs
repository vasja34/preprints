//! Finite checks for the channel experiment. All classification comparisons are exact.
//! The native code advances each word as an integer. The Python control instead
//! intersects equivalence relations on four positions.

use std::collections::{BTreeMap, BTreeSet};

type Quad = [usize; 4];
type Report = BTreeMap<String, String>;

fn split(mut x: usize, m: usize) -> Quad {
    let mut q = [0; 4];
    for z in q.iter_mut().rev() {
        *z = x % m;
        x /= m;
    }
    q
}

fn number(q: Quad, m: usize) -> usize {
    q.into_iter().fold(0, |z, t| z * m + t)
}

fn tuples(m: usize) -> impl Iterator<Item = Quad> {
    (0..m.pow(4)).map(move |x| split(x, m))
}

// The low four bits are ai, bj, ij, ab. Two further bits complete the orbit.
const PAIRS: [(usize, usize); 6] = [(0, 2), (1, 3), (2, 3), (0, 1), (0, 3), (1, 2)];

fn pattern(q: Quad) -> usize {
    PAIRS
        .iter()
        .enumerate()
        .fold(0, |a, (n, &(x, y))| a | (usize::from(q[x] == q[y]) << n))
}

fn named(d: usize, [a, b, i, j]: Quad) -> [bool; 8] {
    [
        a == i && b == j,
        a == i && b == j && i == j,
        a == b && i == j,
        i == j,
        a == j && b == i,
        a == i && i == j,
        b == i && i == j,
        d == 2 && ((a == b) == (i == j)),
    ]
}

const NAMES: [&str; 8] = ["I", "D", "M", "U", "T", "A", "B", "F"];

fn identify(t: &[bool], d: usize) -> usize {
    let names: Vec<_> = (0..8)
        .filter(|&e| tuples(d).enumerate().all(|(n, x)| named(d, x)[e] == t[n]))
        .collect();
    assert_eq!(
        names.len(),
        1,
        "Unexpected survivor or indistinguishable names in dimension {d}"
    );
    names[0]
}

fn trace_weight(t: &[bool], d: usize) -> Option<usize> {
    let diagonal = |i, j| (0..d).filter(|&a| t[number([a, a, i, j], d)]).count();
    let w = diagonal(0, 0);
    if w == 0 {
        return None;
    }
    (0..d)
        .all(|i| (0..d).all(|j| diagonal(i, j) == if i == j { w } else { 0 }))
        .then_some(w)
}

fn products(t: &[bool], d: usize, k: u32) -> Vec<bool> {
    tuples(d.pow(k))
        .map(|mut q| {
            (0..k).all(|_| {
                let pos = number(q.map(|x| x % d), d);
                q = q.map(|x| x / d);
                t[pos]
            })
        })
        .collect()
}

fn unchanged(u: &[bool], m: usize, p: &[usize]) -> bool {
    tuples(m)
        .enumerate()
        .all(|(ix, q)| u[ix] == u[number(q.map(|i| p[i]), m)])
}

fn permutations4() -> Vec<Quad> {
    tuples(4).filter(|&p| pattern(p) == 0).collect()
}

// With a common positive scale, Choi entries are zero or one.
// Nonzero Gram vectors are unit vectors. Inner product one identifies
// equal vectors. Distinct classes have orthogonal representatives.
fn choi_ok(t: &[bool], d: usize) -> bool {
    let m = d * d;
    let c = |u: usize, v: usize| t[number([u % d, v % d, u / d, v / d], d)];
    (0..m).all(|u| {
        (0..m).all(|v| {
            c(u, v) == c(v, u)
                && (!c(u, v) || (c(u, u) && c(v, v) && (0..m).all(|w| c(u, w) == c(v, w))))
        })
    })
}

fn classify(d: usize, square: bool, report: &mut Report) {
    let k = if d == 2 && !square { 3 } else { 2 };
    let m = d.pow(k);
    let permutations = permutations4();
    assert_eq!(permutations.len(), 24);
    let c: Vec<_> = (0..m).map(|x| (x + 1) % m).collect();
    let patterns: BTreeSet<_> = tuples(d).map(pattern).collect();
    let mut flags = [0; 64];
    for (n, p) in patterns.iter().enumerate() {
        flags[*p] = 1usize << n;
    }
    let addresses: Vec<_> = tuples(d).map(|q| flags[pattern(q)]).collect();
    let masks = 1usize << patterns.len();
    let mut traced = 0;
    let mut cases: BTreeMap<String, String> = BTreeMap::new();
    for mask in 0..masks {
        let t: Vec<_> = addresses.iter().map(|x| mask & x != 0).collect();
        let Some(weight) = trace_weight(&t, d) else {
            continue;
        };
        traced += 1;
        let u = products(&t, d, k);
        let passes = if square {
            permutations.iter().all(|p| unchanged(&u, m, p))
        } else {
            unchanged(&u, m, &c)
        };
        if !passes {
            continue;
        }
        // Name the surviving tables only after the test.
        let e = identify(&t, d);
        let herm = (0..d)
            .all(|a| (0..d).all(|b| t[number([a, b, 0, 0], d)] == t[number([b, a, 0, 0], d)]));
        let cp = choi_ok(&t, d);
        let trans = tuples(d)
            .enumerate()
            .all(|(ix, [a, b, i, j])| t[ix] == (a == j && b == i));
        // For survivors, either Choi positivity or transpose proves positivity.
        // Failure of Hermiticity on E00 proves nonpositivity.
        assert_eq!(herm, cp || trans);
        let bits = t
            .iter()
            .map(|&p| if p { '1' } else { '0' })
            .collect::<String>();
        let signature = format!(
            "{weight}:{}{}{}:{bits}",
            herm as u8,
            (cp || trans) as u8,
            cp as u8
        );
        assert_eq!(cases.insert(NAMES[e].to_string(), signature), None);
    }
    let key = if square {
        "square".to_string()
    } else {
        format!("tick{d}")
    };
    report.insert(key.clone(), format!("{masks} {traced} {}", cases.len()));
    for (name, signature) in cases {
        report.insert(format!("{key}.{name}"), signature);
    }
}

fn cell_code(m: usize, u: usize, v: usize) -> Vec<usize> {
    let mut cells = [0; 4];
    for x in 0..m {
        cells[usize::from(x == u) * 2 + usize::from(x == v)] += 1;
    }
    cells.sort_unstable();
    cells.into_iter().filter(|&c| c > 0).collect()
}

fn rank_subsets(m: usize) -> Vec<usize> {
    let lo = cell_code(m, 0, 0);
    let data: Vec<_> = tuples(m)
        .map(|q| {
            let code = PAIRS.iter().enumerate().fold(0, |a, (n, &(u, v))| {
                a | (usize::from(cell_code(m, q[u], q[v]) == lo) << n)
            });
            (code, <[bool; 4]>::try_from(&named(m, q)[..4]).unwrap())
        })
        .collect();
    (0..64)
        .filter(|s| {
            let mut bins = [None; 64];
            data.iter().all(|&(x, value)| {
                let b = &mut bins[x & s];
                *b.get_or_insert(value) == value
            })
        })
        .collect()
}

fn coverage(m: usize, read: impl Fn(Quad) -> bool) -> bool {
    let seen = |a, b, i, j| read([a, b, i, j]) || read([b, a, j, i]);
    (0..m).all(|i| {
        (0..m).all(|j| {
            let mut holes = 0;
            for a in 0..m {
                for b in a..m {
                    if !seen(a, b, i, j) {
                        if a != b {
                            return false;
                        }
                        holes += 1;
                    }
                }
            }
            holes <= 1
        })
    })
}

fn coverage_profile() -> Vec<usize> {
    let mut result = vec![0; 17];
    for mask in 0u32..(1 << 16) {
        if coverage(2, |q| mask & (1 << number(q, 2)) != 0) {
            result[mask.count_ones() as usize] += 1;
        }
    }
    result
}

fn joined(xs: &[usize]) -> String {
    xs.iter()
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn cube_paths() -> Vec<usize> {
    let rotate = |i: usize| (i % 2) * 4 + i / 2;
    let mut costs = vec![usize::MAX; 8usize.pow(4)];
    // The list contains s = rho^-1 c rho c^-2 as an independent trace.
    let edge: Vec<_> = (0..8)
        .map(|x| rotate(rotate((rotate((x + 6) % 8) + 1) % 8)))
        .collect();
    assert_eq!(edge, vec![1, 0, 2, 3, 4, 5, 6, 7]);
    let mut peaks = [0usize; 16];
    for q in tuples(8) {
        let ix = number(q, 8);
        if costs[ix] != usize::MAX {
            continue;
        }
        let mut work = std::collections::VecDeque::from([q]);
        costs[ix] = 0;
        let mut count = 0;
        while let Some(p) = work.pop_front() {
            count += 1;
            let dist = costs[number(p, 8)];
            for y in [
                p.map(rotate),
                p.map(|i| (i + 1) % 8),
                p.map(|i| (i + 7) % 8),
            ] {
                let pos = number(y, 8);
                if costs[pos] == usize::MAX {
                    work.push_back(y);
                    costs[pos] = dist + 1;
                }
            }
        }
        let distinct = q.into_iter().collect::<BTreeSet<_>>().len();
        let expected = (0..distinct).map(|n| 8 - n).product::<usize>();
        assert_eq!(count, expected);
        peaks[distinct] += 1;
    }
    assert_eq!(&peaks[1..5], &[1, 7, 6, 1]);
    edge
}

/// Return all checks as sorted machine-readable key/value records.
pub fn report() -> BTreeMap<String, String> {
    let mut out = Report::new();
    for d in 2usize..=4 {
        classify(d, false, &mut out);
        let query = |[a, b, i, j]: Quad| a < b || (a == b && a != 0 && i <= j);
        assert!(coverage(d, query));
        out.insert(
            format!("addresses{d}"),
            tuples(d).filter(|&q| query(q)).count().to_string(),
        );
    }
    classify(2, true, &mut out);
    for m in [2, 3, 8, 9] {
        out.insert(format!("pairs{m}"), joined(&rank_subsets(m)));
    }
    out.insert("coverage".into(), joined(&coverage_profile()));
    out.insert("edge".into(), joined(&cube_paths()));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn choi_rules_reject_transpose_and_wings() {
        for d in 2..=4 {
            for (e, name) in NAMES.iter().enumerate() {
                if e == 7 && d != 2 {
                    continue;
                }
                let t: Vec<_> = tuples(d).map(|q| named(d, q)[e]).collect();
                assert_eq!(choi_ok(&t, d), e < 4 || e == 7, "{name}");
            }
        }
    }
    #[test]
    fn square_is_too_small() {
        let t: Vec<_> = tuples(2).map(|q| named(2, q)[7]).collect();
        let v = products(&t, 2, 2);
        assert!(permutations4().iter().all(|p| unchanged(&v, 4, p)));
        let u = products(&t, 2, 3);
        assert!(u[number([0, 1, 2, 3], 8)]);
        assert!(!u[number([1, 2, 3, 4], 8)]);
    }
    #[test]
    fn position_matter() {
        assert_eq!(rank_subsets(2), Vec::<usize>::new());
        assert_eq!(rank_subsets(8), [15, 31, 47, 63]);
        let m = coverage_profile();
        assert_eq!(m[7], 256);
        assert_eq!(m.iter().sum::<usize>(), 10935);
    }
}
