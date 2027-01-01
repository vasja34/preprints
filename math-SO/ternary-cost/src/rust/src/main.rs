use std::{collections::VecDeque, fs};
fn visit(g: &[Vec<usize>]) -> usize {
    let mut seen = vec![false; g.len()];
    let mut q = VecDeque::from([0]);
    seen[0] = true;
    while let Some(i) = q.pop_front() {
        for &j in &g[i] {
            if !seen[j] {
                seen[j] = true;
                q.push_back(j)
            }
        }
    }
    seen.into_iter().filter(|&v| v).count()
}
fn audit(g: &[Vec<usize>]) -> usize {
    let n = g.len();
    let mut rev = vec![vec![]; n];
    for (i, a) in g.iter().enumerate() {
        assert!(a.len() == 3 && a[0] != a[1] && a[1] != a[2] && a[0] != a[2]);
        for &j in a {
            rev[j].push(i)
        }
    }
    assert!(rev.iter().all(|v| v.len() == 3));
    assert_eq!(visit(g), n);
    assert_eq!(visit(&rev), n);
    g.iter().enumerate().filter(|(i, x)| x.contains(i)).count()
}
type Mat = Vec<Vec<i64>>;
fn det(m: &Mat) -> i64 {
    if m.is_empty() {
        return 1;
    }
    let mut res = 0;
    for (j, &x) in m[0].iter().enumerate() {
        if x != 0 {
            let sub = m[1..]
                .iter()
                .map(|v| v[..j].iter().chain(&v[j + 1..]).copied().collect())
                .collect();
            res += x * det(&sub) * if j % 2 == 0 { 1 } else { -1 };
        }
    }
    res
}
fn main() {
    let mut c = String::from("name,n,det,value,derivative\n");
    for s in include_str!("../../../tests/fixtures/circuits.txt").lines() {
        let mut k = s.split_whitespace();
        let name = k.next().unwrap();
        let nums = |s: &str| s.bytes().map(|c| (c - b'0') as usize).collect::<Vec<_>>();
        let out = nums(k.next().unwrap());
        let a = k.map(nums).collect::<Vec<_>>();
        let n = a.len();
        let d = if name == "copy" { 2 } else { out.len() };
        let mut m = vec![vec![0; n]; n];
        let mut b = vec![vec![0; n]; d];
        let mut deg = vec![0; n + d];
        for &i in &out {
            deg[i] += 1;
        }
        for (i, v) in a.iter().enumerate() {
            m[i][i] = 1;
            assert!(v.len() == 3 && v[0] != v[1] && v[1] != v[2] && v[0] != v[2]);
            for &j in v {
                deg[j] += 1;
                if j < n {
                    m[i][j] -= 1
                } else {
                    b[j - n][i] += 1
                }
            }
        }
        assert!(deg[..n].iter().all(|v| *v == 3));
        if name == "copy" {
            assert_eq!(deg[n..], [1, 2])
        } else {
            assert!(deg[n..].iter().all(|v| *v == 1))
        }
        let h = det(&m);
        assert_eq!(h.abs(), 1);
        let solve = |v: &Vec<i64>| {
            (0..n)
                .map(|j| {
                    let mut r = m.clone();
                    for i in 0..n {
                        r[i][j] = v[i]
                    }
                    det(&r) / h
                })
                .collect::<Vec<i64>>()
        };
        let first = b.iter().map(solve).collect::<Vec<_>>();
        let next = first.iter().map(solve).collect::<Vec<_>>();
        let mut val = vec![];
        let mut jet = vec![];
        for &i in &out {
            for j in 0..d {
                val.push(first[j][i]);
                jet.push(-next[j][i]);
            }
        }
        let expected = match name {
            "neg" => vec![1],
            "pass" => vec![0],
            "plus" => vec![2],
            "minus" => vec![-2],
            "add" => vec![0, 0, 2, 0],
            "sub" => vec![0, 0, -2, 0],
            "odd" => vec![-1; 4],
            "touch" => vec![0; 4],
            "rect" => vec![0, 2, 0, 1, 0, 1, -1, 0, -1],
            "copy" => vec![3, 1, 1, 1, 1, 1],
            _ => panic!(),
        };
        let u = match name {
            "copy" => vec![1, 0, 1, 0, 1, 0],
            "neg" => vec![-1],
            _ => (0..d * d).map(|i| i64::from(i / d == i % d)).collect(),
        };
        assert_eq!(val, u, "{name}");
        assert_eq!(jet, expected, "{name}");
        let mut any = vec![false; n + d];
        for &o in &out {
            let mut active = vec![false; n + d];
            active[o] = true;
            for _ in 0..n {
                for i in 0..n {
                    if active[i] {
                        for &j in &a[i] {
                            active[j] = true
                        }
                    }
                }
            }
            if name == "touch" {
                assert!(active.iter().all(|&x| x));
            }
            for i in 0..n + d {
                any[i] |= active[i];
            }
        }
        assert!(any.iter().all(|&x| x), "{name}");
        let form = |x: &Vec<i64>| {
            x.iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        };
        c += &format!("{name},{n},{h},{},{}\n", form(&val), form(&jet));
    }
    fs::write("components.csv", c).unwrap();
    let input = fs::read_to_string("regular.csv").unwrap();
    let mut rows = input.lines().skip(1);
    let mut result = "case,n,loops,forward,reverse,incoming_min,incoming_max\n".to_string();
    let small = vec![vec![0, 1, 2]; 3];
    assert_eq!(audit(&small), 3);
    for t in fs::read_to_string("targets.csv").unwrap().lines().skip(1) {
        let parts: Vec<_> = t.split(',').collect();
        let name = parts[0];
        let n = parts.last().unwrap().parse().unwrap();
        let mut g = vec![];
        for i in 0..n {
            let mut col = rows.next().unwrap().split(',');
            assert_eq!(col.next().unwrap(), name);
            assert_eq!(col.next().unwrap().parse::<usize>().unwrap(), i);
            g.push(col.map(|v| v.parse::<usize>().unwrap()).collect());
        }
        let loops = audit(&g);
        result += &format!("{name},{n},{loops},{n},{n},3,3\n");
    }
    assert!(rows.next().is_none());
    fs::write("degree.csv", result).unwrap();
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn closed() {
        assert_eq!(audit(&vec![vec![0, 1, 2]; 3]), 3);
    }
    #[test]
    #[should_panic]
    fn sibling_collision() {
        audit(&[vec![0, 0, 1], vec![1, 2, 0], vec![2, 1, 2]]);
    }
    #[test]
    #[should_panic]
    fn disconnected() {
        audit(&[
            vec![0, 1, 2],
            vec![0, 1, 2],
            vec![0, 1, 2],
            vec![3, 4, 5],
            vec![3, 4, 5],
            vec![3, 4, 5],
        ]);
    }
}
