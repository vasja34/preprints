//! Finite controls for the marked sphere and prescribed matchings.
//!
//! The commands only use orders one through four. An integer stores a matrix
//! row by row, with its top left bit at position zero. All tables are exact.

use std::io::{self, Write};

/// Decode points once. Each step duplicates the previous point set at five heights.
fn points(dimension: usize) -> Vec<[i32; 4]> {
    let mut layer = vec![[0; 4]];
    for axis in 0..dimension {
        let old = layer;
        layer = Vec::with_capacity(5 * old.len());
        for h in -2..=2 {
            for point in &old {
                let mut next = *point;
                next[axis] = h;
                layer.push(next);
            }
        }
    }
    layer
}

/// All ordered pairs on the five-level signed grids, in increasing code order.
pub fn grid(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "dim,x,y,sq")?;
    for d in 1..=4 {
        let layer = points(d);
        for (x, a) in layer.iter().enumerate() {
            for (y, b) in layer.iter().enumerate() {
                let sq: i32 = a.iter().zip(b).map(|(s, t)| (s - t).pow(2)).sum();
                writeln!(out, "{d},{x},{y},{sq}")?;
            }
        }
    }
    Ok(())
}

fn parity(x: u32) -> u32 {
    x.count_ones() & 1
}

fn apply(k: u32, a: u32, x: u32) -> u32 {
    (0..k).map(|j| parity((a >> (k * j)) & x) << j).sum()
}

/// Count the distinct outputs directly. A bit in seen represents a vector.
fn counts(k: u32, a: u32) -> (u32, u32) {
    let mut kernel = 0;
    let mut seen = 0u32;
    for x in 0..1 << k {
        let value = apply(k, a, x);
        seen |= 1 << value;
        if value == 0 {
            kernel += 1;
        }
    }
    (seen.count_ones().ilog2(), kernel)
}

// Reduction by x+1, x²+x+1, x³+x+1, x⁴+x+1 respectively.
fn times(k: u32, mut a: u32, mut b: u32) -> u32 {
    let polynomial = [0, 3, 7, 11, 19][k as usize];
    let mut product = 0;
    while b != 0 {
        if b & 1 != 0 {
            product ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a >> k != 0 {
            a ^= polynomial;
        }
    }
    product
}

fn scalar(k: u32, t: u32) -> u32 {
    let mut m = 0;
    for j in 0..k {
        let col = times(k, t, 1 << j);
        for i in 0..k {
            m |= ((col >> i) & 1) << (i * k + j);
        }
    }
    m
}

/// Count kernels and compute unnormalised sign sums by duality.
/// The CRLF ending belongs to this particular CSV data convention.
pub fn ranks(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "k,bits,rank,kernel_size,sum_field,sum_outer\r")?;
    for k in 1..=4 {
        let n = 1 << k;
        let basis: Vec<_> = (0..k).map(|j| scalar(k, 1 << j)).collect();
        for a in 0..1 << (k * k) {
            let (r, kernel) = counts(k, a);
            let family = if basis.iter().all(|b| parity(a & b) == 0) {
                n
            } else {
                0
            };
            let outer = n * kernel;
            writeln!(out, "{k},{a},{r},{kernel},{family},{outer}\r")?;
        }
    }
    Ok(())
}

/// Each ordered pair of graphs has as many common words as the kernel of their difference.
pub fn graphs(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "k,A,B,common")?;
    for k in 1..=3 {
        let end = 1 << (k * k);
        let kernels: Vec<_> = (0..end).map(|m| counts(k, m).1).collect();
        for a in 0..end {
            for b in 0..end {
                writeln!(out, "{k},{a},{b},{}", kernels[(a ^ b) as usize])?;
            }
        }
    }
    Ok(())
}

/// Predict every projection count using nullities. No projection is listed here.
pub fn probes(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "k,frequency,trace,changes")?;
    for k in 1..=4 {
        let n = 1 << k;
        let id = scalar(k, 1);
        for a in 0..1 << (k * k) {
            let killed = counts(k, a).1;
            let fixed = counts(k, id ^ a).1;
            let changes = n * (n - killed + fixed - 1) / 4;
            writeln!(out, "{k},{a},{},{changes}", parity(id & a))?;
        }
    }
    Ok(())
}

fn trace8(x: u32) -> u32 {
    let y = times(3, x, x);
    x ^ y ^ times(3, y, y)
}

fn dyad(k: u32, u: u32, v: u32) -> u32 {
    (0..k).map(|i| (((u >> i) & 1) * v) << (k * i)).sum()
}

fn trace_product(m: u32, t: u32) -> u32 {
    (0..3).fold(0, |acc, i| {
        acc ^ ((apply(3, m, apply(3, t, 1 << i)) >> i) & 1)
    })
}

type Votes = Vec<(u32, u32)>;

/// Build the two lists independently from field multiplication and field trace.
fn lists() -> (Votes, Votes) {
    let mut tests = Vec::with_capacity(35);
    let mut signs = Vec::with_capacity(105);
    for u in 1..8 {
        let inv = (1..8)
            .find(|&j| times(3, u, j) == 1)
            .expect("nonzero field element");
        for t in 1..8 {
            let c = times(3, t, inv);
            let mask: u32 = (0..3).map(|i| trace8(times(3, c, 1 << i)) << i).sum();
            let (short, long) = if t == 1 {
                (2, 0)
            } else if trace8(t) == 0 {
                (1, 3)
            } else {
                (0, 2)
            };
            tests.extend(std::iter::repeat_n((u, mask), short));
            signs.extend(std::iter::repeat_n((u, mask), long));
        }
    }
    (tests, signs)
}

fn votes(list: &[(u32, u32)], m: u32) -> u32 {
    list.iter().map(|&(u, v)| parity(v & apply(3, m, u))).sum()
}

/// Report every dual frequency, short-move total and prescribed long count.
pub fn strict(out: &mut impl Write) -> io::Result<()> {
    let (short, signs) = lists();
    let far = [scalar(3, 2), scalar(3, 4), scalar(3, 6)];
    writeln!(out, "kind,bits,lower,actual")?;
    for m in 0..512 {
        let lower: u32 = 6 * far.iter().map(|&t| trace_product(m, t)).sum::<u32>();
        writeln!(out, "frequency,{m},{lower},{}", votes(&short, m))?;
    }
    for u in 1..8 {
        for v in 1..8 {
            let m = dyad(3, u, v);
            writeln!(out, "edge,{m},0,{}", votes(&signs, m))?;
        }
    }
    for m in far {
        writeln!(out, "partner,{m},70,{}", votes(&signs, m))?;
    }
    Ok(())
}

// The order-four test uses a different route from the cyclic lookup in Python.
// Convert a mask to the coefficients of x ↦ v_j(u⁻¹x) in the polynomial basis.
// Keep its dyad transposed, so ordinary parity pairs it with a row-packed B.
fn covectors() -> Vec<(u32, [i32; 5])> {
    let weights = [
        [1, 0, 3, 0, 3, 0, 3, 2, 3, 0, 1, 0, 1, 4, 1],
        [1, 0, 15, 0, 15, 0, 15, 14, 15, 0, 1, 0, 1, 28, 1],
        [2, 2, 1, 0, 1, 0, 2, 0, 2, 2, 3, 0, 3, 2, 2],
        [17, 17, 1, 0, 1, 0, 17, 0, 17, 17, 18, 0, 18, 17, 17],
        [0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0],
    ];
    let mut terms = Vec::new();
    for u in 1..16 {
        let inv = (1..16).find(|&j| times(4, u, j) == 1).expect("unit");
        for j in 1..16 {
            let mask = (0..4).map(|i| parity(j & times(4, inv, 1 << i)) << i).sum();
            terms.push((dyad(4, mask, u), weights.map(|r| r[(j - 1) as usize])));
        }
    }
    terms
}

fn four_values(m: u32, terms: &[(u32, [i32; 5])]) -> [i32; 7] {
    let tr = |t| -> i32 {
        (0..4).fold(0, |z, i| z ^ ((apply(4, m, times(4, t, 1 << i)) >> i) & 1)) as i32
    };
    let (h, l) = (tr(1), tr(2) + tr(3));
    let mut sum = [0; 5];
    for &(v, w) in terms {
        if parity(v & m) != 0 {
            for (s, t) in sum.iter_mut().zip(w) {
                *s += t;
            }
        }
    }
    let [a, b, p, r, trial] = sum;
    [
        h,
        l,
        a - 48 * (h + l),
        b - 216 * h - 240 * l,
        trial - 14 * h - 16 * l,
        p,
        r + 30 * tr(7),
    ]
}

/// Emit every order-four endomorphism, including the two negative controls.
pub fn four(out: &mut impl Write) -> io::Result<()> {
    let terms = covectors();
    writeln!(
        out,
        "bits,h,l,slack_mean,slack_minimum,slack_trial,map_mean,map_minimum"
    )?;
    for m in 0..65536 {
        let [h, l, a, b, t, p, r] = four_values(m, &terms);
        writeln!(out, "{m},{h},{l},{a},{b},{t},{p},{r}")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn different_optima() {
        let terms = covectors();
        assert_eq!(terms.len(), 225);
        for x in 1..16 {
            for j in 1..16 {
                let [_, _, a, b, t, p, r] = four_values(dyad(4, x, j), &terms);
                assert!(a >= 0 && b >= 0 && t >= 0 && p <= 96 && r <= 696);
            }
        }
        for (t, n) in [(1, 240), (2, 210), (3, 210)] {
            let check = four_values(scalar(4, t), &terms);
            assert_eq!(&check[5..], &[n, 1590]);
        }
        for t in [6, 7] {
            assert_eq!(&four_values(scalar(4, t), &terms)[..5], &[0, 2, 24, 0, -2]);
        }
    }

    #[test]
    fn first_and_last() {
        assert_eq!(points(4).first(), Some(&[-2; 4]));
        assert_eq!(points(4).last(), Some(&[2; 4]));
        assert_eq!(points(2)[5], [-2, -1, 0, 0]);
    }

    #[test]
    fn field_and_kernel() {
        for k in 1..=4 {
            let n = 1 << k;
            assert_eq!(counts(k, 0), (0, n));
            for s in 1..n {
                assert_eq!(counts(k, scalar(k, s)), (k, 1));
                for t in 1..n {
                    assert_eq!(counts(k, dyad(k, s, t)), (1, n / 2));
                }
            }
        }
    }

    #[test]
    fn weighted_bounds() {
        let (short, signs) = lists();
        assert_eq!((short.len(), signs.len()), (35, 105));
        for m in 0..512 {
            let lower: u32 = [2, 4, 6]
                .iter()
                .map(|&t| 6 * trace_product(m, scalar(3, t)))
                .sum();
            assert!(votes(&short, m) >= lower);
            if counts(3, m).0 == 1 {
                assert!(votes(&signs, m) <= 36);
            }
        }
        for t in [2, 4, 6] {
            assert_eq!(votes(&signs, scalar(3, t)), 70);
        }
    }
}
