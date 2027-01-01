// Exhaustive independent audit in rank three, D=(Z/4)^3.
// Every subspace B with S contained in B occurs once. Lift each radical
// generator by every coset of B and compare the exact two-input closures.
mod returns;
mod square;
use std::collections::{BTreeMap, BTreeSet};
type F = u16;
type Pair = (F, F); // coefficients x0 + 2*x1 in Z/4
const I: F = 273;
#[derive(Clone, Default)]
struct Lin([F; 9]);
impl Lin {
    fn rem(&self, mut v: F) -> F {
        while v != 0 {
            let z = v.trailing_zeros() as usize;
            let u = self.0[z];
            if u == 0 {
                break;
            }
            v ^= u;
        }
        for &row in &self.0 {
            if row != 0 && v & (row & row.wrapping_neg()) != 0 {
                v ^= row;
            }
        }
        v
    }
    fn has(&self, v: F) -> bool {
        self.rem(v) == 0
    }
    fn add(&mut self, v: F) {
        let r = self.rem(v);
        if r == 0 {
            return;
        }
        let k = r.trailing_zeros() as usize;
        assert_eq!(self.0[k], 0);
        for x in &mut self.0 {
            if (*x >> k) & 1 == 1 {
                *x ^= r;
            }
        }
        self.0[k] = r;
    }
    fn make(b: &[F]) -> Self {
        let mut t = Self::default();
        for &x in b {
            t.add(x);
        }
        t
    }
    fn quotient(&self) -> Vec<F> {
        (0..9)
            .filter_map(|i| if self.0[i] == 0 { Some(1 << i) } else { None })
            .fold(vec![0], |mut a, v| {
                for k in 0..a.len() {
                    a.push(a[k] ^ v);
                }
                a
            })
    }
}
fn elem(x: Pair, i: usize) -> F {
    (x.0 >> i & 1) + 2 * (x.1 >> i & 1)
}
fn from_fn(f: impl Fn(usize, usize) -> F) -> Pair {
    let (mut x, mut y) = (0, 0);
    for i in 0..3 {
        for j in 0..3 {
            let t = f(i, j);
            x |= (t & 1) << (3 * i + j);
            y |= (t >> 1 & 1) << (3 * i + j);
        }
    }
    (x, y)
}
fn mult(x: Pair, y: Pair) -> Pair {
    from_fn(|i, j| {
        (0..3)
            .map(|k| elem(x, i * 3 + k) * elem(y, k * 3 + j))
            .sum()
    })
}
fn outer(v: F, l: F) -> Pair {
    from_fn(|i, j| ((v >> (2 * i)) & 3) * ((l >> (2 * j)) & 3))
}
fn pack(v: F) -> F {
    (v & 1) + ((v & 2) << 1) + ((v & 4) << 2)
}
fn planes() -> Vec<[F; 2]> {
    let mut out = vec![];
    for v in 1..8 {
        for w in v + 1..8 {
            if w < (w ^ v) {
                out.push([v, w]);
            }
        }
    }
    assert_eq!(out.len(), 7);
    out
}
fn groups16() -> Vec<Vec<F>> {
    let mut out = vec![];
    for v in 1..8 {
        out.push(vec![pack(v), 2, 8, 32]);
    }
    for [v, w] in planes() {
        let x = (1..8).find(|&x| ![v, w, v ^ w].contains(&x)).unwrap();
        for a in [0, 2 * pack(x)] {
            for b in [0, 2 * pack(x)] {
                out.push(vec![pack(v) + a, pack(w) + b]);
            }
        }
    }
    assert_eq!(out.len(), 35);
    out
}
fn products(e: usize) -> Vec<Vec<Pair>> {
    let mut res = vec![];
    if e == 8 {
        for l in planes() {
            for r in planes() {
                let mut w = vec![];
                for v in l {
                    for z in r {
                        w.push(outer(2 * pack(v), pack(z)));
                    }
                }
                res.push(w);
            }
        }
    } else if e == 10 {
        for l in groups16() {
            for r in groups16() {
                let mut w = vec![];
                for &v in &l {
                    for &z in &r {
                        w.push(outer(v, z));
                    }
                }
                res.push(w);
            }
        }
    }
    res
}
fn rows(s: &Lin) -> Vec<Vec<Pair>> {
    let mut tests = vec![];
    for l in 0..64 {
        let first = (0..3).map(|i| l >> (2 * i) & 3).find(|v| v % 2 != 0);
        if first != Some(1) {
            continue;
        }
        let rows: Vec<_> = (0..64)
            .map(|x| outer(x, l))
            .filter(|(x, _)| s.has(*x))
            .collect();
        tests.push(rows);
    }
    assert_eq!(tests.len(), 28);
    tests
}
// Unique reduced row forms of subspaces of the vector space with basis free.
fn spaces(free: &[F], n: usize, mut f: impl FnMut(&[F])) {
    for pivot in 0usize..1 << free.len() {
        if pivot.count_ones() as usize != n {
            continue;
        }
        let mut base = vec![];
        let mut toggles = vec![];
        for (j, &v) in free.iter().enumerate() {
            if pivot >> j & 1 == 1 {
                for (i, &q) in free.iter().enumerate().skip(j + 1) {
                    if pivot >> i & 1 == 0 {
                        toggles.push((base.len(), q));
                    }
                }
                base.push(v);
            }
        }
        for k in 0..1 << toggles.len() {
            let mut b = base.clone();
            for (j, &(i, v)) in toggles.iter().enumerate() {
                if k >> j & 1 == 1 {
                    b[i] ^= v;
                }
            }
            f(&b);
        }
    }
}
fn enumerate(label: &str, rad: &[F]) {
    let s = Lin::make(&[&[I], rad].concat());
    let free = (0..9)
        .filter(|&i| s.0[i] == 0)
        .map(|i| 1 << i)
        .collect::<Vec<_>>();
    let sc = rad.len() + 1;
    assert_eq!(9 - free.len(), sc);
    // The chosen generators have disjoint supports and binary 0/1 representatives.
    let mut index = [usize::MAX; 512];
    for t in 0..1usize << sc {
        let mut x = if t & 1 == 1 { I } else { 0 };
        for (i, &u) in rad.iter().enumerate() {
            if t >> (i + 1) & 1 == 1 {
                assert_eq!(x & u, 0);
                x |= u;
            }
        }
        index[x as usize] = t >> 1;
    }
    let probes = rows(&s);
    // The reduction of a passing matrix must already be in S by the field bound.
    let mut all = BTreeMap::new();
    for e in (6..=12).step_by(2) {
        if e > 9 + sc || e < 2 * sc {
            continue;
        }
        let dim = e - sc;
        let mut n = [0usize; 8];
        let mut signatures = BTreeSet::new();
        let prod = products(e)
            .into_iter()
            .filter(|v| v.iter().all(|x| s.has(x.0)))
            .collect::<Vec<_>>();
        spaces(&free, dim - sc, |ext| {
            n[0] += 1;
            let mut b = s.clone();
            for &v in ext {
                b.add(v);
            }
            for &u in rad {
                for &v in ext {
                    if !b.has(mult((u, 0), (v, 0)).0) || !b.has(mult((v, 0), (u, 0)).0) {
                        return;
                    }
                }
            }
            n[1] += 1;
            let q = b.quotient();
            assert_eq!(q.len(), 1 << (9 - dim));
            let rem: Vec<_> = (0..512).map(|x| b.rem(x)).collect();
            let liftcount = q.len().pow(rad.len() as u32);
            for mut id in 0..liftcount {
                let mut y = vec![0];
                let mut lifts = vec![];
                for &u in rad {
                    let a = q[id % q.len()];
                    id /= q.len();
                    lifts.push((u, a));
                    for i in 0..y.len() {
                        y.push(y[i] ^ a);
                    }
                }
                let err = |p: &Pair| rem[p.1 as usize] ^ y[index[p.0 as usize]];
                if !lifts
                    .iter()
                    .all(|&x| lifts.iter().all(|&z| err(&mult(x, z)) == 0))
                {
                    continue;
                }
                n[2] += 1;
                // The difference vanishes on a free plane iff it is a column times its primitive equation.
                let mut extra = q.clone();
                for row in &probes {
                    let r: Vec<_> = row.iter().map(err).collect();
                    extra.retain(|v| r.contains(v));
                    if extra.len() == 1 {
                        break;
                    }
                }
                assert!(extra.contains(&0) && extra.len().is_power_of_two());
                if extra.len() > 1 {
                    n[3] += 1;
                }
                let mut cover = b.clone();
                for &v in &extra {
                    cover.add(v);
                }
                assert_eq!(q.len(), extra.len() * cover.quotient().len());
                let mut key = cover.0.to_vec();
                key.extend(lifts.iter().map(|x| cover.rem(x.1)));
                if !signatures.insert(key.clone()) {
                    n[4] += 1;
                }
                // Necessary conditions from the penultimate invariant factor (or the next two).
                let pass = match e {
                    6 => true,
                    8 | 10 => prod.iter().any(|g| g.iter().all(|v| err(v) == 0)),
                    12 => dim == 9,
                    _ => unreachable!(),
                };
                if pass {
                    n[5] += 1;
                    if extra.len() > 1 {
                        n[6] += 1;
                    }
                    if all.insert(key, (e, b.0, lifts)).is_some() {
                        n[7] += 1;
                    }
                }
            }
        });
        println!("{label},{e},{}", n.map(|x| x.to_string()).join(","));
        assert_eq!(n[7], 0);
        if label == "scalar" && e == 6 {
            assert_eq!(n[0], 200787);
            assert_eq!(n[6], 168);
        } else {
            assert_eq!(n[6], 0);
        }
    }
}
fn main() {
    if std::env::args().len() > 1 {
        assert_eq!(std::env::args().collect::<Vec<_>>()[1..], ["--tables"]);
        square::generate();
        return;
    }
    println!(
        "residue,e,planes,bimodules,rings,defects,duplicate_in_layer,retained,defects_retained,duplicate_retained_across_layers"
    );
    for (label, r) in [
        ("scalar", vec![]),
        ("N", vec![2]),
        ("row", vec![2, 4]),
        ("col", vec![32, 4]),
        ("Jordan", vec![2 + 32, 4]),
        ("all", vec![2, 32, 4]),
    ] {
        enumerate(label, &r);
    }
}

#[cfg(test)]
mod checks {
    use super::*;

    #[test]
    fn incidence() {
        let groups = groups16();
        let mut distinct = BTreeSet::new();
        for group in groups {
            let mut data = BTreeSet::from([0]);
            for g in group {
                let old = data.clone();
                for v in old {
                    for k in 1..4 {
                        let mut w = 0;
                        for i in [0, 2, 4] {
                            w |= ((((v >> i) & 3) + k * ((g >> i) & 3)) & 3) << i;
                        }
                        data.insert(w);
                    }
                }
            }
            assert_eq!(data.len(), 16);
            assert!(distinct.insert(data));
        }
        assert_eq!(distinct.len(), 35);
    }
    #[test]
    fn off_diagonal_order_matters() {
        assert_eq!(mult((2, 0), (32, 0)), (4, 0));
        assert_eq!(mult((32, 0), (2, 0)), (0, 0));
        assert_eq!(mult((I, I), (I, I)), (I, 0));
        assert!(!Lin::make(&[I]).has(4));
    }
}
