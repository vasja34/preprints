//! Finite controls for class transfer, the missing-multiple sentence and joint profiles.
use std::env;

const BASES: [i128; 8] = [2, 3, 5, 7, 11, 13, 17, 19];

fn labels(p: i128) -> (i128, i128) {
    if p == 2 {
        return (3, 5);
    }
    let mut r = 1;
    while (0..p).any(|u| (u * u - r) % p == 0) {
        r += 8;
    }
    (r, r + p)
}

fn product(p: i128, t: i128) -> i128 {
    let (r, s) = labels(p);
    [p, r, p * r, s, p * s]
        .into_iter()
        .map(|u| t * t - u)
        .product()
}

fn order(mut u: i128, p: i128) -> (i128, i128) {
    assert_ne!(u, 0);
    let mut k = 0;
    while u % p == 0 {
        u /= p;
        k += 1;
    }
    (k, u)
}

fn local() {
    println!("p,r,s,t,order");
    for p in BASES {
        let (r, s) = labels(p);
        for t in 0..p * p {
            let (power, _) = order(product(p, t), p);
            println!("{p},{r},{s},{t},{power}");
        }
    }
}

fn solutions() {
    println!("p,k,d,m,t,order,success");
    for p in BASES {
        let (r, s) = labels(p);
        for k in 1..=3 {
            for d in 1..=48 {
                let (a, m) = order(d, p);
                let mut t = 0;
                while [p, r, p * r, s, p * s]
                    .into_iter()
                    .fold(1, |a, c| (a * ((t * t - c) % m)) % m)
                    != 0
                {
                    t += p;
                    assert!(t < p * m);
                }
                let (b, n) = order(product(p, t), p);
                let success = i32::from(b * k >= 2 * k + 1 + a && n % m == 0);
                println!("{p},{k},{d},{m},{t},{b},{success}");
            }
        }
    }
}

fn lengths(mask: u32) -> impl Iterator<Item = u32> {
    (1..=6).filter(move |d| mask & (1 << (d - 1)) != 0)
}

fn common(mask: u32, flip: bool) -> u32 {
    let mut bits = 0;
    for h in 1..=6 {
        if lengths(mask).all(|d| (h % d == 0) != flip) {
            bits |= 1 << (h - 1);
        }
        if lengths(mask).all(|d| (d % h != 0) != flip) {
            bits |= 1 << (h + 5);
        }
    }
    bits
}

fn classes() {
    println!("source,target,existential,universal,fail_e,fail_u,principal_only");
    for a in 1..64 {
        for b in 1..64 {
            let e = common(a, false) & !common(b, false);
            let u = common(a, true) & !common(b, true);
            let first = |bits: u32| {
                if bits == 0 {
                    0
                } else {
                    bits.trailing_zeros() + 1
                }
            };
            println!(
                "{a},{b},{},{},{},{},{}",
                u32::from(e == 0),
                u32::from(u == 0),
                first((e >> 6) & b),
                first(u & b),
                u32::from(e & 63 == 0)
            );
        }
    }
}

fn profiles() {
    println!("selection,threshold,profiles");
    for sel in 0..128_u32 {
        for b in [1, 2] {
            let mut family = 1_u32;
            let mut at_one = 0;
            for (i, n) in BASES[..7].iter().enumerate() {
                if sel & (1 << i) != 0 {
                    at_one |= i + 1;
                    for d in b..=*n {
                        if n % d == 0 && d > 1 {
                            family |= 1 << (i + 1);
                        }
                    }
                }
            }
            if b == 1 {
                family |= 1 << at_one;
            }
            println!("{sel},{b},{family}");
        }
    }
}
fn main() {
    match env::args().nth(1).as_deref() {
        Some("classes") => classes(),
        Some("local") => local(),
        Some("solutions") => solutions(),
        Some("profiles") => profiles(),
        _ => std::process::exit(2),
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn extra_copy_blocks_even_lengths() {
        assert_eq!(order(product(2, 0), 2), (3, -225));
        for t in -10..=10 {
            assert_eq!(order(product(2, t), 2).0, 3);
        }
        assert_eq!(product(2, 4) / 8 % 7, 0);
    }
    #[test]
    fn designated_base() {
        for p in BASES {
            assert_eq!(order(product(p, 0), p).0, 3);
            if p != 2 {
                assert_eq!(order(product(p, 1), p).0, 0);
            }
        }
    }
}
