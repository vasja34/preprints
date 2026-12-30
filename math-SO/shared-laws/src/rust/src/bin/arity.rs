//! Finite tests of one-witness formulas. Native output uses exact integer operations.
use std::env;
fn bit(i: u32) -> u32 {
    1 << (i - 1)
}
fn members(mask: u32) -> impl Iterator<Item = u32> {
    (1..=10).filter(move |i| mask & bit(*i) != 0)
}
fn maximal(mask: u32) -> u32 {
    members(mask)
        .filter(|x| !members(mask).any(|y| y > *x && y % x == 0))
        .map(bit)
        .sum()
}
fn targets() {
    println!("threshold,selected,spectrum,maxima,raw,optimal,wasted");
    for b in 1..=5 {
        for raw in 0..1 << (11 - b) {
            let m = raw << (b - 1);
            let closure: u32 = (b..=10)
                .filter(|i| members(m).any(|h| h % i == 0))
                .map(bit)
                .sum();
            let hi = maximal(closure);
            println!(
                "{b},{m},{closure},{hi},{},{},{}",
                m.count_ones(),
                hi.count_ones(),
                u32::from(m != hi)
            );
        }
    }
}
fn coefficients(maxima: u32) -> Vec<i128> {
    let mut row = vec![1];
    for m in members(maxima) {
        let mut fresh = vec![0; row.len() + 1];
        for (j, &x) in row.iter().enumerate() {
            fresh[j] -= i128::from(m) * x;
            fresh[j + 1] += x;
        }
        row = fresh;
    }
    row
}
fn expressions() {
    println!("maxima,d,products,horner,direct");
    for m in (0..1024).filter(|m| maximal(*m) == *m) {
        let row = coefficients(m);
        for d in (-12_i128..=12).filter(|x| *x != 0) {
            let (mut horner, mut direct) = (0u32, 0u32);
            for x in (-10_i128..=10).filter(|t| *t != 0) {
                let mut v = x;
                for a in row.iter().rev().skip(1) {
                    v = d * v * x + a * x;
                }
                if v == 0 {
                    horner |= 1 << (x + 10);
                }
                if members(m).any(|u| d * x * x == i128::from(u) * x) {
                    direct |= 1 << (x + 10);
                }
            }
            println!("{m},{d},{},{horner},{direct}", row.len() - 1);
        }
    }
}
fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn contrast() {
    println!("n,odd,next_opposite,bounded_roots,free_roots,common_bits");
    let mut lcm = 1u128;
    for n in 1..=64u128 {
        if n % 2 == 1 {
            lcm = lcm / gcd(lcm, n) * n;
        }
        let bounded = (1..=n).step_by(2).filter(|&d| d * 3 > n).count();
        let ok = (1..=n).all(|d| (lcm.is_multiple_of(d)) == (d % 2 != 0));
        assert!(ok);
        println!(
            "{n},{},{},{bounded},{},{}",
            n % 2,
            n + 1,
            u32::from(n > 1),
            lcm.ilog2() + 1
        );
    }
}
fn main() {
    match env::args().nth(1).as_deref() {
        Some("targets") => targets(),
        Some("expressions") => expressions(),
        Some("contrast") => contrast(),
        _ => std::process::exit(2),
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn remove_proper_divisors_only() {
        assert_eq!(maximal(0), 0);
        assert_eq!(maximal(bit(1) | bit(3) | bit(5)), bit(3) | bit(5));
        assert_eq!(maximal(bit(1) | bit(3) | bit(5) | bit(9)), bit(9) | bit(5));
    }
}
