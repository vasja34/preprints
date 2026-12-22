//! Exact finite grids and two independently counted indices in cyclic groups.
use super::degree;
use std::collections::BTreeSet;
use std::io::{self, Write};

fn direct_grid(q: u32, a: u32, n: u32, m: u32) -> (u32, u32) {
    let total = q.pow(n * m);
    let mut missing = 0;
    for mut v in 0..total {
        let mut covered = false;
        for _ in 0..m {
            let mut ok = true;
            for _ in 0..n {
                ok &= v % q < a;
                v /= q;
            }
            covered |= ok;
        }
        missing += u32::from(!covered);
    }
    (total, missing)
}

pub fn grids(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "alphabet,success,width,count,total,missing")?;
    for q in 2_u32..=6 {
        for a in 0..=q {
            for n in 1..=4 {
                for m in 0..=4 {
                    if u64::from(q).pow(n * m) > 20000 {
                        continue;
                    }
                    let (total, missing) = direct_grid(q, a, n, m);
                    writeln!(out, "{q},{a},{n},{m},{total},{missing}")?;
                }
            }
        }
    }
    Ok(())
}

fn directed(x: &BTreeSet<i32>, y: &BTreeSet<i32>, p: i32) -> u32 {
    let count = x.intersection(y).count();
    assert!(count > 0 && x.len().is_multiple_of(count));
    degree(x.len() / count, p)
}

pub fn lengths(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "prime,n,a,b,t,xt,yt,difference,error,distance,answer")?;
    for p in [2_i32, 3, 5] {
        for n in 0..=4 {
            let groups: Vec<BTreeSet<i32>> = (0..=n)
                .map(|i| (0..p.pow(n)).step_by(p.pow(i) as usize).collect())
                .collect();
            for (a, x) in groups.iter().enumerate() {
                for (b, y) in groups.iter().enumerate() {
                    let answer = directed(x, y, p);
                    let mut best = 0;
                    for (t, z) in groups.iter().enumerate() {
                        let (xt, yt) = (directed(x, z, p), directed(y, z, p));
                        let delta = xt.saturating_sub(yt);
                        let error = answer.checked_sub(delta).expect("directed upper bound");
                        let dist = yt + directed(z, y, p);
                        assert!(error <= dist);
                        best = best.max(delta);
                        writeln!(
                            out,
                            "{p},{n},{a},{b},{t},{xt},{yt},{delta},{error},{dist},{answer}"
                        )?;
                    }
                    assert_eq!(best, answer);
                }
            }
        }
    }
    Ok(())
}

fn counts(modulus: i64, value: i64) -> (i64, i64) {
    let kernel = (0..modulus).filter(|x| (x * value) % modulus == 0).count() as i64;
    let mut seen = vec![false; modulus as usize];
    for x in 0..modulus {
        seen[(x * value).rem_euclid(modulus) as usize] = true;
    }
    let size = seen.into_iter().filter(|x| *x).count() as i64;
    assert!(size > 0 && size * kernel == modulus);
    (kernel, modulus / size)
}

pub fn menu(out: &mut impl Write, args: &[String]) -> io::Result<()> {
    fn integer(s: &str) -> io::Result<i64> {
        s.parse::<i64>()
            .map_err(|_| io::Error::other("use signed decimal integers"))
    }
    let (p, words) = args
        .split_first()
        .ok_or_else(|| io::Error::other("a prime is required"))?;
    let p = integer(p)?;
    if !(2..=97).contains(&p) || (2..p).any(|d| p % d == 0) {
        return Err(io::Error::other("use a prime from 2 through 97"));
    }
    if words.len() > 16 {
        return Err(io::Error::other("at most 16 multipliers"));
    }
    let mut terms = Vec::new();
    let mut cap = 0;
    for w in words {
        let n = integer(w)?;
        if n == 0 || n.unsigned_abs() > 1_000_000 {
            return Err(io::Error::other(
                "use nonzero multipliers of magnitude at most 1000000",
            ));
        }
        let mut t = n;
        let mut b = 0;
        while t % p == 0 {
            b += 1;
            t /= p;
        }
        cap = cap.max(b);
        terms.push(n);
    }
    let m = p.pow(cap + 1);
    let h = m * p;
    if h > 1_000_000 {
        return Err(io::Error::other(
            "enumeration limit of 1000000 residues exceeded",
        ));
    }
    terms.extend([m, h]);
    writeln!(
        out,
        "prime,cap,multiplier,lower_kernel,lower_index,upper_kernel,upper_index"
    )?;
    for n in terms {
        let (x, y) = counts(m, n);
        let (u, v) = counts(h, n);
        writeln!(out, "{p},{cap},{n},{x},{y},{u},{v}")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shapes() {
        assert_eq!(direct_grid(2, 1, 1, 2), (4, 1));
        assert_eq!(direct_grid(2, 1, 2, 2), (16, 9));
        assert_eq!(direct_grid(3, 1, 2, 3), (729, 512));
        assert_eq!(direct_grid(4, 4, 2, 0), (1, 1));
    }
    #[test]
    fn two_counts() {
        assert_eq!(counts(81, -27), (27, 27));
        assert_eq!(counts(81, 81), (81, 81));
        assert_eq!(counts(729, 81), (81, 81));
    }
    #[test]
    fn reject() {
        for s in [
            "",
            "3 0",
            "3 -0",
            "4 2",
            "2 x",
            "3 9 0",
            "97 9409",
            "5 -9223372036854775808",
        ] {
            let args: Vec<String> = s.split_whitespace().map(String::from).collect();
            let mut sink = Vec::new();
            assert!(menu(&mut sink, &args).is_err());
            assert!(sink.is_empty());
        }
    }
}
