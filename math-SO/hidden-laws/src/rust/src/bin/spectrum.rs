use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufWriter, Write};

type Z = i64;
type Triple = [Z; 3];
type Output = BufWriter<File>;
fn file(name: &str) -> Output {
    BufWriter::new(File::create(name).unwrap())
}
fn signature(p: Z, l: u32, h: Z, rows: &[Triple]) -> Vec<bool> {
    let mut result = Vec::new();
    for k in 1..=l {
        let q = p.pow(k);
        let stable = |u: Z, v: Z| {
            rows.iter()
                .all(|[r, y, z]| (h * z * u * u - (r * u + y * v) * v) % q == 0)
        };
        for v in 0..q {
            result.push(stable(1, v));
        }
        for u in 0..q / p {
            result.push(stable(p * u, 1));
        }
    }
    result
}
fn all_rows(q: Z) -> Vec<Triple> {
    let mut rows = Vec::new();
    for r in 0..q {
        for y in 0..q {
            for z in 0..q {
                rows.push([r, y, z]);
            }
        }
    }
    rows
}
fn subgroups(p: Z, b: u32) -> BTreeSet<Vec<Triple>> {
    let n = p.pow(b);
    let mut out = BTreeSet::new();
    for g in all_rows(n) {
        if b > 0 && g.iter().all(|x| x % p == 0) {
            continue;
        }
        let mut span: Vec<Triple> = (0..n).map(|k| g.map(|v| v * k % n)).collect();
        span.sort_unstable();
        out.insert(span);
    }
    if b == 2 {
        let rows = all_rows(p);
        for u in &rows {
            for v in &rows {
                let mut span: Vec<Triple> = Vec::new();
                for i in 0..p {
                    for j in 0..p {
                        span.push(std::array::from_fn(|k| p * ((u[k] * i + v[k] * j) % p)));
                    }
                }
                span.sort_unstable();
                span.dedup();
                if span.len() == n as usize {
                    out.insert(span);
                }
            }
        }
    }
    let count = (0..=b)
        .flat_map(|i| (0..=b - i).map(move |j| p.pow(2 * i + j)))
        .sum::<Z>();
    assert_eq!(count, out.len() as Z);
    out
}
fn reachable(p: Z, a: u32, c: u32) -> Vec<BTreeSet<Triple>> {
    let h = p.pow(c);
    let q = p.pow(a + c);
    let mut out = vec![BTreeSet::new(); a as usize + 1];
    for x in 0..q {
        for y in 0..q {
            for z in 0..q / h {
                if (x * x + y * h * z + 1) % q != 0 {
                    continue;
                }
                if y % p == 0 && h * z % p == 0 && 2 * x % p == 0 {
                    continue;
                }
                for (b, row) in out.iter_mut().enumerate() {
                    let n = p.pow(b as u32);
                    row.insert([2 * x % n, y % n, z % n]);
                }
            }
        }
    }
    out
}
// Bit mask 1 = only negative, 2 = only positive, 3 = both.
fn expected(p: Z, a: u32, c: u32, f0: Z, f1: Z) -> u8 {
    match (c, p % 4, f0, f1) {
        (0, 3, 0, _) | (0, 1, 2, _) => 2,
        (0, 1 | 2, 0, _) => 3,
        (0, 2, 1, 1) => {
            if a == 1 {
                2
            } else {
                3
            }
        }
        (1.., 1, 2, _) | (2.., 1, 1, 2) => 2,
        (1, 1, 1, 1) => {
            if a == 0 {
                2
            } else {
                3
            }
        }
        (1, 2, 1, 1) => {
            if a <= 1 {
                2
            } else {
                3
            }
        }
        _ => 1,
    }
}
fn finite_runs() {
    let mut out = file("spectrum.csv");
    writeln!(out, "p,a,c,rings,positive_rings,unary_families,no,yes,both").unwrap();
    for p in [2i64, 3, 5] {
        let groups: Vec<_> = (0..=2).map(|b| subgroups(p, b)).collect();
        for a in 0..=2 {
            for c in 0..=2 {
                if a + c == 0 {
                    continue;
                }
                let candidates = reachable(p, a, c);
                let mut families = BTreeMap::new();
                let (mut rings, mut positive) = (0, 0);
                for (b, set) in candidates.iter().enumerate() {
                    let n = p.pow(b as u32);
                    for group in &groups[b] {
                        let yes = group.iter().any(|g| set.contains(g));
                        let mut test = group.clone();
                        test.extend([[n, 0, 0], [0, n, 0], [0, 0, n]]);
                        let sig = signature(p, a + c, p.pow(c), &test);
                        *families.entry(sig).or_insert(0u8) |= if yes { 2 } else { 1 };
                        rings += 1;
                        positive += i64::from(yes);
                    }
                }
                let mut counts = [0; 4];
                for (sig, &mask) in &families {
                    let lines = p as usize + 1;
                    let f0 = sig[..lines].iter().filter(|&&x| x).count() as Z;
                    let f1 = if f0 != 1 {
                        -1
                    } else if a + c < 2 {
                        1
                    } else {
                        1 + sig[lines..lines * lines].iter().filter(|&&x| x).count() as Z
                    };
                    assert_eq!(
                        mask,
                        expected(p, a, c, f0, f1),
                        "p={p} a={a} c={c} f0={f0} f1={f1}"
                    );
                    counts[mask as usize] += 1;
                }
                writeln!(
                    out,
                    "{p},{a},{c},{rings},{positive},{},{},{},{}",
                    families.len(),
                    counts[1],
                    counts[2],
                    counts[3]
                )
                .unwrap();
            }
        }
    }
}
fn main() {
    finite_runs()
}
