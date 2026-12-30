use std::fmt::Write;
type Out = String;
fn file(_name: &str, header: &str) -> Out {
    format!("{header}\n")
}
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}
fn lcm(a: i64, b: i64) -> i64 {
    a / gcd(a, b) * b
}
fn disc(d: i64) -> bool {
    d % 4 == 0 || d % 4 == 3
}
fn root(m: i64, d: i64) -> Option<i64> {
    let t = d % 2;
    (0..m).find(|x| (x * x - t * x + (d + t * t) / 4) % m == 0)
}
type Mat = [i64; 4];
fn mul([a, b, c, d]: Mat, [x, y, z, w]: Mat) -> Mat {
    [a * x + b * z, a * y + b * w, c * x + d * z, c * y + d * w]
}
fn sub(a: Mat, b: Mat) -> Mat {
    std::array::from_fn(|i| a[i] - b[i])
}
fn scalar(z: i64) -> Mat {
    [z, 0, 0, z]
}
pub fn run(name: &str) -> String {
    let mut f = file("spectrum", "level,delta,trace,det,admissible,a,b,c,d");
    let mut g = file(
        "commutators",
        "level,multiplier,c11,c12,c21,c22,negative_square",
    );
    for m in 0..=48 {
        for d in (1..=256).filter(|&d| disc(d)) {
            let t = d % 2;
            let u = (d + t * t) / 4;
            let a = root(m, d);
            assert_eq!(a.is_some(), (0..4 * m).any(|y| (y * y + d) % (4 * m) == 0));
            if let Some(x) = a {
                let y = (x * (t - x) - u) / m;
                let z = t - x;
                let w = [x, y, m, z];
                assert_eq!(sub(mul(w, w), [t * x, t * y, t * m, t * z]), scalar(-u));
                writeln!(f, "{m},{d},{t},{u},1,{x},{y},{m},{z}").unwrap();
            } else {
                writeln!(f, "{m},{d},{t},{u},0,,,,").unwrap();
            }
        }
        for i in 0..=16 {
            let a = [1, 0, 0, 0];
            let b = [0, 1, i * m, 0];
            let c = sub(mul(a, b), mul(b, a));
            assert_eq!(mul(c, c), scalar(-i * m));
            writeln!(g, "{m},{i},{},{},{},{},{}", c[0], c[1], c[2], c[3], m * i).unwrap();
        }
    }
    let mut h = file("inclusion", "source,target,bound,subset,first_difference");
    for n in 1..=48 {
        for m in 1..=48 {
            let bound = 4 * lcm(n, m);
            let diff = (1..=bound)
                .filter(|&d| disc(d))
                .find(|&d| root(n, d).is_some() && root(m, d).is_none());
            assert_eq!(diff.is_none(), n % m == 0);
            writeln!(
                h,
                "{n},{m},{bound},{},{}",
                i32::from(diff.is_none()),
                diff.unwrap_or(0)
            )
            .unwrap();
        }
    }
    assert!(root(2, 7).is_some());
    assert!((1..=256).all(|x| root(2, 4 * x).is_some() && root(1, 4 * x).is_some()));
    let mut j = file(
        "collisions",
        "delta_cap,precision_cap,positive_level,delta,modulus,reduced_entry,answer",
    );
    for cap in [4, 8, 12] {
        let m = (1..=cap)
            .filter(|&d| disc(d))
            .fold(12, |a, d| lcm(a, d * d));
        for d in (1..=cap).filter(|&d| disc(d)) {
            assert_eq!(m % (d * d), 0);
            // -d cannot be a square modulo 4 d². Check that obstruction on the small modulus directly.
            assert!(!(0..4 * d * d).any(|x| (x * x + d) % (4 * d * d) == 0));
            for q in 1..=4 {
                assert_eq!(m % q, 0);
                writeln!(j, "{cap},4,{m},{d},{q},0,0").unwrap()
            }
        }
    }
    match name {
        "spectrum" => f,
        "commutators" => g,
        "inclusion" => h,
        _ => j,
    }
}
