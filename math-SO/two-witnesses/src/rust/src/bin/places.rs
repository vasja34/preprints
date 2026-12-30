//! Observation on one ordered pair and action equations at two consecutive precisions.
use std::env;

type Map = [i32; 4];
const LEVELS: [i32; 4] = [1, 2, 3, 6];
fn gcd(mut a: i32, mut b: i32) -> i32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn unpack(mut n: i32, q: i32) -> Map {
    let mut a = [0; 4];
    for v in a.iter_mut().rev() {
        *v = n % q;
        n /= q;
    }
    a
}
fn product([a, b, c, d]: Map, [e, f, g, h]: Map, q: i32) -> Map {
    [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h].map(|n| n.rem_euclid(q))
}
fn all(s: i32, q: i32) -> Vec<Map> {
    let r = gcd(s, q);
    (0..q.pow(4))
        .map(|v| unpack(v, q))
        .filter(|&[x, y, z, h]| (y + z) % r == 0 && (x + 3 * z - h) % r == 0)
        .collect()
}
fn unary() {
    println!("s,x,y,size,per_output,bits");
    for s in LEVELS {
        let family = all(s, 6);
        for x in 0..6 {
            for y in 0..6 {
                let mut seen = [0; 36];
                for [a, b, c, d] in &family {
                    let k = (6 * ((a * x + b * y) % 6) + (c * x + d * y) % 6) as usize;
                    seen[k] += 1;
                }
                let mut bits = 0_u64;
                for (i, &n) in seen.iter().enumerate() {
                    assert!(n == 0 || n == seen[0]);
                    if n > 0 {
                        bits |= 1 << i;
                    }
                }
                let count = bits.count_ones();
                assert_eq!(count as i32, (6 / gcd(gcd(x, y), 6)).pow(2));
                println!("{s},{x},{y},{count},{},{bits}", seen[0]);
            }
        }
    }
}
fn roots(s: i32, q: i32, third: bool) -> Vec<Map> {
    let mut list = Vec::new();
    for a in all(s, q) {
        let mut v = product(a, a, q);
        if third {
            for (x, y) in v.iter_mut().zip(a) {
                *x += y;
            }
        }
        v[0] += 1;
        v[3] += 1;
        if v.iter().all(|x| x % q == 0) {
            list.push(a);
        }
    }
    list
}
fn scalar([a, b, c, d]: Map, p: i32) -> bool {
    (a - d) % p == 0 && b % p == 0 && c % p == 0
}
fn samples(detail: bool) {
    println!(
        "{}",
        if detail {
            "s,q,question,x,y,z,w,is_scalar"
        } else {
            "s,q,question,actions,roots,scalar_roots"
        }
    );
    for s in LEVELS {
        for (p, q) in [(2, 2), (2, 4), (3, 3), (3, 9)] {
            for flag in [false, true] {
                let question = if flag { "U" } else { "Q" };
                let rays = roots(s, q, flag);
                if detail {
                    for m in rays {
                        let [x, y, z, w] = m;
                        println!(
                            "{s},{q},{question},{x},{y},{z},{w},{}",
                            u8::from(scalar(m, p))
                        );
                    }
                } else {
                    let hits = rays.iter().filter(|&&m| scalar(m, p)).count();
                    println!(
                        "{s},{q},{question},{},{},{hits}",
                        all(s, q).len(),
                        rays.len()
                    );
                }
            }
        }
    }
}
fn commuting() {
    println!("s,turn,third,scalar,commute");
    let code = |[a, b, c, d]: Map| ((a * 2 + b) * 2 + c) * 2 + d;
    for s in LEVELS {
        for t in roots(s, 2, false) {
            for u in roots(s, 2, true) {
                let ok = product(t, u, 2) == product(u, t, 2);
                assert!(!ok || scalar(t, 2));
                println!(
                    "{s},{},{},{},{}",
                    code(t),
                    code(u),
                    u8::from(scalar(t, 2)),
                    u8::from(ok)
                );
            }
        }
    }
}
fn main() -> Result<(), &'static str> {
    match env::args().nth(1).as_deref() {
        Some("oneplace") => unary(),
        Some("polynomials") => samples(false),
        Some("rootlist") => samples(true),
        Some("simultaneous") => commuting(),
        _ => return Err("select a declared table"),
    }
    Ok(())
}
