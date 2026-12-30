//! Independent finite experiments for transfer. Every nonzero certificate is checked over Z.
use std::{collections::BTreeSet, env};
type Mat = [i64; 4];
const SPEC: [(i64, u32); 5] = [(1, 1), (1, 2), (2, 2), (1, 3), (2, 3)];
fn prod([a, b, c, d]: Mat, [e, f, g, h]: Mat) -> Mat {
    [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h]
}
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a.abs()
}
fn member(p: i64, a: i64, depth: u32, [x, y, z, w]: Mat) -> bool {
    let q = p.pow(depth);
    (x - w) % q == 0 && (y + p * a * z) % q == 0
}
fn orbit(x: i64, y: i64, a: i64, b: u32) -> [u64; 12] {
    let g = gcd(27, gcd(x, y));
    let q = 3_i64.pow(b);
    let steps = [(x, y), (-3 * a * y, x), (g * q, 0), (0, g * q)];
    let mut todo = vec![(0, 0)];
    let mut mask = [0; 12];
    mask[0] = 1;
    while let Some((r, s)) = todo.pop() {
        for (i, j) in steps {
            let u = (r + i).rem_euclid(27);
            let v = (s + j).rem_euclid(27);
            let l = (27 * u + v) as usize;
            if mask[l / 64] >> (l % 64) & 1 == 0 {
                mask[l / 64] |= 1 << (l % 64);
                todo.push((u, v));
            }
        }
    }
    mask
}
// Primitive projective directions, split by the invertible entry.
fn lines(a: i64, b: u32, q: i64) -> usize {
    let n = 3_i64.pow(b);
    (0..q)
        .map(|y| (1, y))
        .chain((0..q).step_by(3).map(|x| (x, 1)))
        .filter(|&(x, y)| (x * x + 3 * a * y * y) % q == 0 && n % q == 0)
        .count()
}
fn records() {
    println!("x,y,a,b,card,line3,line9,mask_hex");
    for x in 0..27 {
        for y in 0..27 {
            let full = orbit(x, y, 1, 1);
            for (a, b) in SPEC {
                let got = orbit(x, y, a, b);
                assert_eq!(got, full);
                let len = got.iter().map(|k| k.count_ones()).sum::<u32>();
                let mask = got
                    .iter()
                    .rev()
                    .map(|k| format!("{k:016x}"))
                    .collect::<String>();
                let (l3, l9) = (lines(a, b, 3), lines(a, b, 9));
                assert_eq!((l3, l9), (1, 0));
                println!("{x},{y},{a},{b},{len},{l3},{l9},{mask}")
            }
        }
    }
}
fn change(t: i64, r: i64) -> Mat {
    let s = (1..27).find(|s| (r * s) % 27 == 1).unwrap();
    let g = prod([1, t, 0, 1], [2 * r - r * r * s, r * s - 1, 1 - r * s, s]);
    assert_eq!(g[0] * g[3] - g[1] * g[2], 1);
    g
}
fn cover() {
    println!("gap,y,z,target,i,j,k,l");
    let mut count = 0;
    for gap in 0..27 {
        for y in 0..27 {
            for z in 0..27 {
                let orig = [gap, y, z, 0];
                if !member(3, 1, 2, orig) {
                    continue;
                }
                let (target, [i, j, k, l]) = if member(3, 2, 2, orig) {
                    (3, [1, 0, 0, 1])
                } else {
                    let g = [1, 4, 7]
                        .into_iter()
                        .flat_map(|r| [0, 9, 18].map(|t| change(t, r)))
                        .find(|&g @ [a, b, c, d]| {
                            member(3, 1, 3, prod(prod(g, orig), [d, -b, -c, a]))
                        })
                        .expect("uncovered action");
                    (4, g)
                };
                count += 1;
                println!("{gap},{y},{z},{target},{i},{j},{k},{l}");
            }
        }
    }
    assert_eq!(count, 243);
}
// Precision q^2. The term q^2 t^2 from x^2 vanishes. The remaining equation
// q z w = p a z^2 - K modulo q^2 has a solution exactly at the gcd test.
fn tests() {
    println!("p,a,b,n,factor,K,candidates,yes,x,y,z,w");
    for (p, d) in [(3_i64, 2), (7, 3), (11, 2)] {
        for b in 1..=3 {
            for a in [1, d] {
                if p == 3 && b == 1 && a != 1 {
                    continue;
                }
                let q = p.pow(b);
                for r in 0..=3 {
                    let n = p.pow(r);
                    for f in [1, p, p * d] {
                        let k = f * n * n;
                        let count = (0..q)
                            .filter(|&z| (p * a * z * z - k) % gcd(q * z, q * q) == 0)
                            .count();
                        let t = [0, -f * n, n, 0];
                        let yes = member(p, a, b, t);
                        assert_eq!(count > 0, yes);
                        assert_eq!(prod(t, t), [-k, 0, 0, -k]);
                        let [x, y, z, w] = if yes { t } else { [0; 4] };
                        println!(
                            "{p},{a},{b},{n},{f},{k},{count},{},{x},{y},{z},{w}",
                            u8::from(yes)
                        );
                    }
                }
            }
        }
    }
}
type Profiles = BTreeSet<u32>;
// Each bit denotes one world. A disjunction can use the very same variable.
fn unions(atoms: &[u32]) -> Profiles {
    let mut result = Profiles::from([0]);
    for a in atoms {
        let new: Vec<_> = result.iter().map(|s| s | a).collect();
        result.extend(new)
    }
    result
}
fn verdict(profiles: &Profiles, s: u32, t: u32, all: u32) -> String {
    let covers = |a: u32, b: u32, z: u32| a & z != a || b & z == b;
    let some = |a: u32, b: u32, z: u32| a & z == 0 || b & z != 0;
    [
        profiles.iter().all(|&e| covers(s, t, e)),
        profiles.iter().all(|&e| covers(s, t, all ^ e)),
        profiles.iter().all(|&e| some(s, t, e)),
        profiles.iter().all(|&e| some(s, t, all ^ e)),
    ]
    .map(|v| if v { "1" } else { "0" })
    .concat()
}
fn comparisons() {
    println!("mark,source,target,translated,single,full");
    for mark in [6, 27] {
        let scales = if mark == 6 {
            vec![1_i64, 2, 3, 6]
        } else {
            SPEC.map(|(_, b)| 3_i64.pow(b)).to_vec()
        };
        let all = (1 << scales.len()) - 1;
        let depth: Vec<_> = scales
            .iter()
            .map(|t| {
                scales
                    .iter()
                    .enumerate()
                    .map(|(i, s)| if t % s == 0 { 1 << i } else { 0 })
                    .sum()
            })
            .collect();
        let mut atoms = depth.clone();
        if mark == 27 {
            for a in [1, 2] {
                for j in 0..=2 {
                    let r = SPEC
                        .iter()
                        .enumerate()
                        .map(|(i, &(u, b))| {
                            if member(3, u, b, [0, -3 * a * 3_i64.pow(j), 3_i64.pow(j), 0]) {
                                1 << i
                            } else {
                                0
                            }
                        })
                        .sum();
                    atoms.push(r)
                }
            }
        }
        let restricted = unions(&depth);
        let one = unions(&atoms);
        let mut pairs = Vec::new();
        for a in &atoms {
            for b in &atoms {
                pairs.push(a & b)
            }
        }
        let two = unions(&pairs);
        eprintln!(
            "mark {mark} counts of profiles: {}, {}, {}",
            restricted.len(),
            one.len(),
            two.len()
        );
        for s in 1..=all {
            for t in 1..=all {
                println!(
                    "{mark},{s},{t},{},{},{}",
                    verdict(&restricted, s, t, all),
                    verdict(&one, s, t, all),
                    verdict(&two, s, t, all)
                )
            }
        }
    }
}
fn main() {
    match env::args().nth(1).as_deref() {
        Some("records") => records(),
        Some("cover") => cover(),
        Some("tests") => tests(),
        Some("comparisons") => comparisons(),
        _ => panic!("table required"),
    }
}
