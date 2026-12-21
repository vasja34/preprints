//! Exhaustive image and orbit counts independent of the rank and gcd formulas.
use std::collections::BTreeSet;
use std::process::ExitCode;

fn exponent(mut size: usize, base: usize) -> usize {
    assert!(size > 0 && base > 1);
    let mut power = 0;
    while size.is_multiple_of(base) {
        size /= base;
        power += 1;
    }
    assert_eq!(size, 1);
    power
}

// -3, -2, -1 encode zero, the plane and the horizontal line.
// Other labels give (slope * t, t) in the specified arithmetic.
fn domain(k: i32, q: usize, multiply: impl Fn(usize, usize) -> usize) -> Vec<(usize, usize)> {
    match k {
        -3 => vec![(0, 0)],
        -2 => (0..q).flat_map(|x| (0..q).map(move |y| (x, y))).collect(),
        -1 => (0..q).map(|x| (x, 0)).collect(),
        _ => (0..q).map(|t| (multiply(k as usize, t), t)).collect(),
    }
}

fn interval() {
    println!(
        "prime,kind,a,b,c,d,source,rank_mod,local_rank,defect,projection,image_size,overlap,aug_size"
    );
    for p in [2usize, 3, 5, 7] {
        let q = p * p;
        let matrices = (0..q * q)
            .map(|m| [m % p, m / p % p, m / q % p, m / (p * q) % p])
            .chain([[1, 0, 0, p], [p, 0, 0, p], [q, 0, 0, q], [1, p, 0, 0]]);
        for [a, b, c, d] in matrices {
            for k in -3..=p as i32 + 1 {
                // The last slope is p², so it repeats the vertical line.
                let points = domain(k, q, |s, t| if s == p + 1 { 0 } else { s * t % q });
                let dim = exponent(points.len(), q);
                let mut residues = BTreeSet::new();
                let mut projected = BTreeSet::new();
                let mut image = BTreeSet::new();
                let mut overlap = BTreeSet::new();
                for (x, y) in points {
                    let (u, v) = ((a * x + b * y) % q, (c * x + d * y) % q);
                    residues.insert((u % p, v % p));
                    image.insert((u, v));
                    if u % p == 0 && v % p == 0 {
                        projected.insert((x % p, y % p));
                        overlap.insert((u, v));
                    }
                }
                let mut lifts = BTreeSet::new();
                for &(u, v) in &residues {
                    for i in 0..p {
                        for j in 0..p {
                            lifts.insert((u + i * p, v + j * p));
                        }
                    }
                }
                let rank = exponent(residues.len(), p);
                let local = exponent(image.len(), p) - exponent(overlap.len(), p);
                let defect = 4 - exponent(lifts.len(), p);
                let kernel = exponent(projected.len(), p);
                assert_eq!((local, defect + rank, kernel + rank), (rank, 2, dim));
                println!(
                    "{p},{k},{a},{b},{c},{d},{dim},{rank},{local},{defect},{kernel},{},{},{}",
                    image.len(),
                    overlap.len(),
                    lifts.len()
                );
            }
        }
    }
}

// Multiply binary polynomials modulo X² + X + 1.
fn mul(a: usize, b: usize) -> usize {
    let z = (a * (b & 1)) ^ (a * (b & 2));
    if z & 4 == 0 { z } else { z ^ 7 }
}

fn block(z: usize, x: usize, u: usize) -> (usize, usize) {
    let (lo, hi) = (z & 1, z >> 1);
    ((lo * x) ^ (hi * u), (hi * x) ^ ((lo ^ hi) * u))
}

fn extension() {
    println!("code,space,rank0,rank1,restriction,stable");
    for m in 0..256 {
        let matrix = [m % 4, m / 4 % 4, m / 16 % 4, m / 64];
        let [a, b, c, d] = matrix;
        for k in -3..=3 {
            let points = domain(k, 4, mul);
            let rank = |[a, b, c, d]: [usize; 4]| {
                let image = points
                    .iter()
                    .map(|&(x, y)| (mul(a, x) ^ mul(b, y), mul(c, x) ^ mul(d, y)))
                    .collect::<BTreeSet<_>>();
                exponent(image.len(), 4)
            };
            let r = rank(matrix);
            let s = rank(matrix.map(|z| mul(z, z)));
            // Enumerate the restriction on two independent copies of the domain.
            let mut combined = BTreeSet::new();
            for &(x, y) in &points {
                for &(u, v) in &points {
                    let row = |a, b| {
                        let (i, j) = block(a, x, u);
                        let (l, h) = block(b, y, v);
                        (i ^ l, j ^ h)
                    };
                    combined.insert((row(a, b), row(c, d)));
                }
            }
            let t = exponent(combined.len(), 4);
            assert_eq!(t, r + s);
            if k <= 1 {
                assert_eq!(r, s);
            }
            println!("{m},{k},{r},{s},{t},{}", u8::from(k <= 1));
        }
    }
}

fn torus() {
    println!("d,e,dimension,components,period");
    for d in 1..=32 {
        for e in 1..=32 {
            let mut seen = vec![false; d * e];
            let (mut count, mut length) = (0, 0);
            for start in 0..d * e {
                if seen[start] {
                    continue;
                }
                let mut at = start;
                let mut n = 0;
                loop {
                    assert!(!seen[at]);
                    seen[at] = true;
                    at = ((at / e + 1) % d) * e + (at % e + 1) % e;
                    n += 1;
                    if at == start {
                        break;
                    }
                }
                assert!(count == 0 || n == length);
                length = n;
                count += 1;
            }
            assert_eq!(count * length, d * e);
            println!("{d},{e},{},{count},{length}", d * e);
        }
    }
}

fn transfer() {
    println!("prime,n,m,k,fiber,unit,composite,projected");
    for p in [2, 3, 5, 7] {
        for n in 1usize..=60 {
            for m in (1..=n).filter(|m| n % m == 0) {
                for k in (1..=m).filter(|k| m % k == 0) {
                    let mut first = vec![0; m];
                    let mut direct = vec![0; k];
                    let mut both = vec![0; k];
                    let mut projected = vec![0; m];
                    let mut unit = vec![0; m];
                    for i in 0..n {
                        let u = (i * i + i + 1) % p;
                        let j = i % m;
                        first[j] += u;
                        direct[i % k] += u;
                        projected[j] += u * (2 * j + 1);
                        unit[j] += 1;
                    }
                    for j in 0..m {
                        assert_eq!(unit[j] * m, n);
                        assert_eq!(projected[j], first[j] * (2 * j + 1));
                        both[j % k] += first[j];
                    }
                    assert_eq!(both, direct);
                    println!(
                        "{p},{n},{m},{k},{},{},{},{}",
                        unit[0],
                        unit[0] % p,
                        both[0] % p,
                        projected.iter().sum::<usize>() % p
                    );
                }
            }
        }
    }
}

fn window() {
    println!("hundredths,millionths");
    // Composite Simpson integration from zero to the signed threshold.
    const N: i32 = 1024;
    for j in -300..=300 {
        let h = f64::from(j) / (100.0 * f64::from(N));
        let mut sum = 0.0;
        for i in 0..=N {
            let x = h * f64::from(i);
            let weight = if i == 0 || i == N {
                1.0
            } else if i % 2 == 1 {
                4.0
            } else {
                2.0
            };
            sum += weight * (-x * x / 2.0).exp();
        }
        let r = 0.5 - h * sum / (3.0 * (2.0 * std::f64::consts::PI).sqrt());
        println!("{j},{}", (1e6 * r).round() as i64);
    }
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    match (args.next().as_deref(), args.next()) {
        (Some("interval"), None) => interval(),
        (Some("extension"), None) => extension(),
        (Some("torus"), None) => torus(),
        (Some("transfer"), None) => transfer(),
        (Some("window"), None) => window(),
        _ => {
            eprintln!("usage: shtuka-controls interval|extension|torus|transfer|window");
            return ExitCode::from(2);
        }
    }
    ExitCode::SUCCESS
}
