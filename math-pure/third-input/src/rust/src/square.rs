// A strict arity-three pair at the prime square, with no restriction on substitutions.
use crate::returns;
use returns::{graph, out, profiles};
use std::io::Write;
type Z = i128;
fn example(p: Z, a: Z) -> [[Z; 9]; 2] {
    if p == 3 {
        let c = a;
        return [[0, -c, 0, c, 0, -c, 0, 0, -1], [0, 1, 0, 1, 0, -1, 0, 0, 0]];
    }
    let p2 = p * p;
    let centre = |x: Z, m: Z| (x + m / 2).rem_euclid(m) - m / 2;
    let b = centre(
        (1..p2).find(|&t| (a * t - 1).rem_euclid(p2) == 0).unwrap(),
        p2,
    );
    let c = (a * b - 1) / p2;
    assert_eq!(a * b - p * p * c, 1);
    let d0 = [-1, 0, 0, 0, -a, -p, 0, -p * c, -b];
    let l = [1, a, b];
    let mut d1 = [0; 9];
    for i in 0..3 {
        d1[4 * i] = centre(l[i] * (l[(i + 1) % 3] + l[(i + 2) % 3]), p);
        if i < 2 {
            d1[4 * i + 1] = centre(-l[i + 1], p);
        }
    }
    [d0, d1]
}
pub fn generate() {
    // Two non-isomorphic orders at modulus eight. Inputs are fixed independently of the DAG.
    let pair = [
        ("first", ["011111100", "000111001", "100111000"]),
        ("second", ["111110111", "010011000", "111010000"]),
    ];
    for d in 3..=20 {
        let pack = pair.map(|(name, q)| {
            let mut f = [[0; 9]; 4];
            f[0] = [-8, 0, 0, 0, -8, 0, 0, 0, -8];
            for j in 1..=3 {
                for (i, u) in q[j - 1].bytes().enumerate() {
                    f[j][i] = -Z::from(u - b'0') * (1 << (3 - j));
                }
            }
            (format!("cube_{name}"), profiles(d, &f, 1))
        });
        println!("cube delay {d} budget {} {}", pack[0].1.0, pack[1].1.0);
        if pack.iter().any(|v| v.1.0 < 0) {
            continue;
        }
        for (name, (_, t, m)) in pack {
            graph(&name, t, m);
        }
        break;
    }

    // Exceptional characteristic two. The scaled quadratic term is completed by a monic cubic.
    let raw = [
        [-4, 0, 0, 0, -4, 0, 0, 0, -4],
        [-2, 0, -2, -2, 0, 0, 0, 0, 0],
        [-1, -1, 0, 0, -1, -1, -1, -1, 0],
    ];
    for d in 3..=25 {
        let (slots, t, m) = profiles(d, &raw, 1);
        println!("2 delay {d} budget {slots}");
        if slots >= 0 {
            graph("p2", t, m);
            break;
        }
    }

    let mut blocks = out("square_blocks.csv", "p,name,a,block,entries");
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] {
        let pair = [("u", if p == 3 { 1 } else { 2 }), ("v", -(p - 1) / 2)];
        for (name, a) in pair {
            for (i, row) in example(p, a).iter().enumerate() {
                writeln!(
                    blocks,
                    "{p},{name},{a},{i},{}",
                    row.map(|x| x.to_string()).join(" ")
                )
                .unwrap();
            }
        }
        for d in 3..=26 {
            let pack =
                pair.map(|(name, a)| (format!("p{p}_{name}"), profiles(d, &example(p, a), p)));
            println!("{p} delay {d} budget {} {}", pack[0].1.0, pack[1].1.0);
            if pack.iter().any(|v| v.1.0 < 0) {
                continue;
            }
            for (name, (_, t, m)) in pack {
                graph(&name, t, m);
            }
            break;
        }
    }
}
