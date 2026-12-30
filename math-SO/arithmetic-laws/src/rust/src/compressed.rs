use std::fmt::Write;
type Out = String;
fn file(_name: &str, header: &str) -> Out {
    format!("{header}\n")
}
type Pair = (i64, i64);
type Table = Vec<(usize, usize)>;
type Mat = [[i64; 2]; 2];
fn sum(v: Pair, w: Pair) -> Pair {
    (v.0 + w.0, v.1 + w.1)
}
fn scale(a: i64, v: Pair) -> Pair {
    (a * v.0, a * v.1)
}
fn apply(a: Mat, v: Pair) -> Pair {
    (a[0][0] * v.0 + a[0][1] * v.1, a[1][0] * v.0 + a[1][1] * v.1)
}
fn connected(t: &Table) {
    for r in 0..t.len() {
        let mut seen = vec![false; t.len()];
        let mut todo = vec![r];
        while let Some(i) = todo.pop() {
            if !seen[i] {
                seen[i] = true;
                todo.extend([t[i].0, t[i].1]);
            }
        }
        assert!(seen.iter().all(|x| *x));
    }
}
fn split(t: &Table, v: &[i64]) -> Vec<i64> {
    let mut w = vec![0; t.len()];
    for (i, &(a, b)) in t.iter().enumerate() {
        w[a] += v[i];
        w[b] += v[i];
    }
    w
}
fn project(q: &[Pair], v: &[i64]) -> Pair {
    q.iter()
        .zip(v)
        .fold((0, 0), |z, (&p, &a)| sum(z, scale(a, p)))
}
fn weights(t: &Table, q: &[Pair]) {
    connected(t);
    for (i, &(a, b)) in t.iter().enumerate() {
        assert_eq!(q[i], sum(q[a], q[b]));
    }
}
fn auxiliary(t: &mut Table, q: &mut Vec<Pair>, i: usize, j: usize) -> usize {
    t.push((i, j));
    q.push(sum(q[i], q[j]));
    t.len() - 1
}
pub fn family(m: i64) -> (Table, Vec<Pair>) {
    // A,B,C,D,X,Y. Coordinates (C-D,D).
    let mut t = vec![(0, 4), (1, 4), (2, 5), (3, 5), (0, 2), (1, 3)];
    let mut q = vec![(-1, -1), (0, -1 - m), (1, 1), (0, 1), (0, 0), (0, 0)];
    let bits = format!("{:b}", m + 1);
    let mut last = 3;
    for b in bits.chars().skip(1) {
        last = auxiliary(&mut t, &mut q, last, last);
        if b == '1' {
            last = auxiliary(&mut t, &mut q, last, 3);
        }
    }
    t[5] = (1, last);
    (t, q)
}
pub fn run(name: &str) -> String {
    let mut summary = file(
        "levels",
        "level,types,min_lift_entry,max_lift_entry,stationary_det",
    );
    let mut raw = file(
        "tables",
        "level,parent,left,right,weight1,weight2,positive_correction",
    );
    for m in 0..=96 {
        let (t, q) = family(m);
        weights(&t, &q);
        let n = t.len();
        let mut u = vec![0; n];
        u[2] = 1;
        u[3] = -1;
        let mut w = vec![0; n];
        w[0] = 1;
        w[1] = -1;
        for v in [&u, &w] {
            assert_eq!(split(&t, v), *v);
        }
        assert_eq!(project(&q, &u), (1, 0));
        assert_eq!(project(&q, &w), (-1, m));
        let v: Vec<i64> = u.iter().zip(&w).map(|(a, b)| a + b).collect();
        assert_eq!(project(&q, &v), (0, m));
        // Flow from Y through the acyclic auxiliary part, back to D.
        let mut flow = vec![0; n];
        flow[..6].fill(1_i64 << n);
        if n > 6 {
            flow[n - 1] = flow[5] / 2;
            for j in (6..n).rev() {
                for x in [t[j].0, t[j].1] {
                    if x >= 6 {
                        flow[x] += flow[j] / 2;
                    }
                }
            }
        }
        assert_eq!(
            split(&t, &flow),
            flow.iter().map(|x| 2 * x).collect::<Vec<_>>()
        );
        assert_eq!(project(&q, &flow), (0, 0));
        assert!(flow.iter().all(|x| *x > 0));
        for i in 0..n {
            writeln!(
                raw,
                "{m},{i},{},{},{},{},{}",
                t[i].0, t[i].1, q[i].0, q[i].1, flow[i]
            )
            .unwrap();
        }
        let mut lo = i64::MAX;
        let mut hi = 0;
        // E11, E12, m E21, E22, -I on the quotient.
        for (h, a) in [
            [[1, 0], [0, 0]],
            [[0, 1], [0, 0]],
            [[0, 0], [m, 0]],
            [[0, 0], [0, 1]],
            [[-1, 0], [0, -1]],
        ]
        .iter()
        .enumerate()
        {
            let mut cols = vec![vec![0i64; n]; n];
            for j in 0..n {
                for i in 0..n {
                    let id = i64::from(i == j);
                    let base = match h {
                        0 => u[i] * q[j].0,
                        1 => u[i] * q[j].1,
                        2 => v[i] * q[j].0,
                        3 => id - u[i] * q[j].0,
                        _ => -id,
                    };
                    let z = base + (m + 3) * flow[i];
                    lo = lo.min(z);
                    hi = hi.max(z);
                    cols[j][i] = z;
                }
                assert_eq!(project(&q, &cols[j]), apply(*a, q[j]));
            }
            for (j, &(x, y)) in t.iter().enumerate() {
                assert_eq!(
                    split(&t, &cols[j]),
                    cols[x]
                        .iter()
                        .zip(&cols[y])
                        .map(|(b, c)| b + c)
                        .collect::<Vec<_>>()
                );
            }
        }
        assert!(lo > 0);
        writeln!(summary, "{m},{n},{lo},{hi},{m}").unwrap();
    }
    if name == "tables" { raw } else { summary }
}
