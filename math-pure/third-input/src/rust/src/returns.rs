// Shared signed polynomial, Kraft completion and binary DAG arithmetic for rank three.
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};
type Z = i128;
pub fn out(name: &str, head: &str) -> BufWriter<File> {
    let mut o = BufWriter::new(File::create_new(name).unwrap());
    writeln!(o, "{head}").unwrap();
    o
}
type Tree = Vec<[Z; 8]>;
pub fn profiles(d: usize, b: &[[Z; 9]], p: Z) -> (Z, Vec<Tree>, Vec<[Z; 9]>) {
    let n = b.len();
    assert!((2..=4).contains(&n));
    let h = (n + 1) * d + n - 1;
    let mut a = vec![[0; 9]; h + 2]; // z Psi(z)
    let mut t = vec![vec![[0; 8]; h + 1]; 4];
    for (i, tree) in t.iter_mut().enumerate() {
        tree[1][i] = 1;
    }
    // Horner multiplication by 1-z or by z^(d+1).
    for j in 0..9 {
        let id = Z::from(j % 4 == 0);
        a[0][j] = id;
        a[1][j] = -id;
        let mut f = vec![id];
        for e in (0..n).rev() {
            let mut next = vec![0; (d + 1) * (n - e) + 1];
            for (k, v) in f.iter().enumerate() {
                next[k] += v;
                next[k + 1] -= v;
            }
            next[(d + 1) * (n - e)] -= p.pow((n - e) as u32) * b[e][j];
            f = next;
        }
        for k in 0..=d {
            let coeff = |j: usize| -> Z {
                match n {
                    2 => 1,
                    3 => (j + 1) as Z,
                    4 => ((j + 1) * (j + 2) / 2) as Z,
                    _ => unreachable!(),
                }
            };
            let u = if k < d {
                coeff(k)
            } else {
                1 - (0..d).map(coeff).sum::<Z>()
            };
            for (l, v) in f.iter().enumerate() {
                a[k + l][j] -= u * v;
            }
        }
        assert!(a[..d].iter().all(|row| row[j] == 0));
        assert_eq!(a.iter().map(|r| r[j]).sum::<Z>(), p.pow(n as u32) * b[0][j]);
        for k in 1..=h {
            let v = a[k + 1][j];
            let tr = &mut t[1 + j % 3][k];
            tr[5 + j / 3] += v;
            tr[4] -= v;
        }
    }
    for k in 1..=h {
        for j in 4..8 {
            let base = Z::from(k == d) - t.iter().map(|tr| tr[k][j]).min().unwrap();
            for tr in &mut t {
                tr[k][j] += base;
            }
        }
    }
    let kraft = |tr: &Tree| {
        tr.iter()
            .enumerate()
            .map(|(k, row)| row.iter().sum::<Z>().checked_mul(1 << (h - k)).unwrap())
            .sum::<Z>()
    };
    let slots = (1i128 << h) - kraft(&t[0]);
    for tr in &mut t {
        assert_eq!((1i128 << h) - kraft(tr), slots);
        if slots < 0 {
            continue;
        }
        for (k, row) in tr.iter_mut().enumerate().skip(1) {
            row[4] += (slots >> (h - k)) & 1;
        }
        assert_eq!(kraft(tr), 1i128 << h);
        assert!(tr[d][4..].iter().all(|&n| n > 0));
    }
    (slots, t, a)
}
pub fn graph(name: &str, t: Vec<Tree>, a: Vec<[Z; 9]>) {
    let mut rules = vec![[0usize; 2]; 8];
    let mut reps: Vec<_> = (0..8).map(|j| vec![j]).collect();
    let mut term = out(
        &format!("{name}_terminals.csv"),
        "root,depth,label,multiplicity",
    );
    for (i, tr) in t.iter().enumerate() {
        rules[i] = [i, 4];
        let mut bucket = vec![vec![]; tr.len()];
        for (k, row) in tr.iter().enumerate() {
            for (l, &n) in row.iter().enumerate() {
                assert!(n >= 0);
                if n == 0 {
                    continue;
                }
                writeln!(term, "{i},{k},{l},{n}").unwrap();
                let mut z = n;
                let mut h = 0;
                while z > 0 {
                    if z % 2 == 1 {
                        while reps[l].len() <= h {
                            let p = *reps[l].last().unwrap();
                            reps[l].push(rules.len());
                            rules.push([p, p]);
                        }
                        bucket[k - h].push(reps[l][h]);
                    }
                    z >>= 1;
                    h += 1;
                }
            }
        }
        for k in (1..tr.len()).rev() {
            let layer = std::mem::take(&mut bucket[k]);
            assert_eq!(layer.len() % 2, 0);
            for pair in layer.chunks_exact(2) {
                bucket[k - 1].push(rules.len());
                rules.push([pair[0], pair[1]]);
            }
        }
        assert_eq!(bucket[0].len(), 1);
        rules[i + 4] = [i + 4, bucket[0][0]];
    }
    let n = rules.len();
    let mut table = out(&format!("{name}_rules.csv"), "parent,left,right");
    for (j, &[x, y]) in rules.iter().enumerate() {
        writeln!(table, "{j},{x},{y}").unwrap();
    }
    for reverse in [false, true] {
        let mut edges = vec![vec![]; n];
        for (v, row) in rules.iter().enumerate() {
            for &w in row {
                if reverse {
                    edges[w].push(v);
                } else {
                    edges[v].push(w);
                }
            }
        }
        let mut seen = vec![false; n];
        let mut todo = vec![0];
        while let Some(v) = todo.pop() {
            if !seen[v] {
                seen[v] = true;
                todo.extend_from_slice(&edges[v]);
            }
        }
        assert!(seen.iter().all(|&v| v));
    }
    let mut all = vec![];
    for i in 0..4 {
        let root = rules[4 + i][1];
        assert!(root >= 8 && rules[root].contains(&i));
        let mut frontier = BTreeMap::from([(root, 1i128)]);
        let mut tr = vec![[0; 8]; t[i].len()];
        for row in &mut tr {
            let mut next = BTreeMap::new();
            for (j, v) in frontier {
                if j < 8 {
                    row[j] += v;
                } else {
                    for k in rules[j] {
                        assert!(k < j);
                        *next.entry(k).or_default() += v;
                    }
                }
            }
            frontier = next;
        }
        assert!(frontier.is_empty());
        assert_eq!(tr, t[i]);
        all.push(tr);
    }
    assert_eq!(a[0], [0; 9]);
    for k in 0..t[0].len() {
        for j in 0..3 {
            let diff = |b| -> Z { all[j + 1][k][b] - all[0][k][b] };
            for i in 0..3 {
                assert_eq!(diff(i + 5), a[k + 1][3 * i + j]);
            }
            assert_eq!((4..8).map(diff).sum::<Z>(), 0);
        }
    }
    println!(
        "{name}: n={n}, equal_siblings={}, terminal_total={} PASS",
        rules.iter().filter(|v| v[0] == v[1]).count(),
        t.iter().flatten().flatten().sum::<Z>()
    );
}
