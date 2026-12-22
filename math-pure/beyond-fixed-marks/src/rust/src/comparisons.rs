//! Small exact controls for images, layers and changes of coefficients.
//! The finite loops have fixed input ranges. Assertions are active in release builds.
use super::degree;
use std::collections::BTreeSet;
use std::io::{self, Write};

pub fn depth(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "p,a,b,c,d,rank0,rank1,rank2,len3")?;
    for p in [2, 3, 5] {
        for a in -3..=3 {
            for b in -3..=3 {
                for c in -3..=3 {
                    for d in -3..=3 {
                        let mut length = [0; 4];
                        let mut m = 1;
                        for slot in &mut length[1..] {
                            m *= p;
                            let mut kernel = 0;
                            for x in 0..m {
                                for y in 0..m {
                                    if (a * x + b * y) % m == 0 && (c * x + d * y) % m == 0 {
                                        kernel += 1;
                                    }
                                }
                            }
                            assert!(kernel > 0 && m * m % kernel == 0);
                            *slot = degree((m * m / kernel) as usize, p);
                        }
                        write!(out, "{p},{a},{b},{c},{d}")?;
                        for w in length.windows(2) {
                            write!(out, ",{}", w[1] - w[0])?;
                        }
                        writeln!(out, ",{}", length[3])?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn entries(p: i32, m: i32) -> [i32; 4] {
    let q = p * p;
    match m - q * q {
        0 => [1, 0, 0, p],
        1 => [p, 0, 0, p],
        2 => [q, 0, 0, q],
        3 => [1, p, 0, 0],
        _ => [m % p, (m / p) % p, (m / q) % p, (m / (q * p)) % p],
    }
}

pub fn interval(out: &mut impl Write) -> io::Result<()> {
    writeln!(
        out,
        "prime,kind,a,b,c,d,source,rank_mod,local_rank,defect,projection,image_size,overlap,aug_size"
    )?;
    for p in [2, 3, 5, 7] {
        let q = p * p;
        for m in 0..q * q + 4 {
            let [a, b, c, d] = entries(p, m);
            for k in -3..=p + 1 {
                let s = match k {
                    -3 => 0,
                    -2 => 2,
                    _ => 1,
                };
                let mut residues = BTreeSet::new();
                let mut sol = BTreeSet::new();
                let mut image = BTreeSet::new();
                let mut overlap = BTreeSet::new();
                let mut aug = BTreeSet::new();
                for i in 0..if s > 0 { q } else { 1 } {
                    for j in 0..if s == 2 { q } else { 1 } {
                        let (x, y) = if k < 0 {
                            (i, j)
                        } else {
                            ((if k == p + 1 { q } else { k }) * i % q, i)
                        };
                        let (u, v) = ((a * x + b * y) % q, (c * x + d * y) % q);
                        residues.insert((u % p, v % p));
                        if u % p == 0 && v % p == 0 {
                            sol.insert((x % p, y % p));
                            overlap.insert((u, v));
                        }
                        image.insert((u, v));
                    }
                }
                for &(u, v) in &residues {
                    for i in 0..p {
                        for j in 0..p {
                            aug.insert((u + i * p, v + j * p));
                        }
                    }
                }
                let r = degree(residues.len(), p);
                let e = degree(image.len(), p) - degree(overlap.len(), p);
                let g = degree(sol.len(), p);
                let h = 4 - degree(aug.len(), p);
                assert!(r == e && h + r == 2 && g + r == s);
                writeln!(
                    out,
                    "{p},{k},{a},{b},{c},{d},{s},{r},{e},{h},{g},{},{},{}",
                    image.len(),
                    overlap.len(),
                    aug.len()
                )?;
            }
        }
    }
    Ok(())
}

// Binary polynomial representatives. The low coefficient is bit zero.
fn product(mut a: u32, mut b: u32, order: u32, poly: u32) -> u32 {
    let mut r = 0;
    while b > 0 {
        if b & 1 != 0 {
            r ^= a;
        }
        a <<= 1;
        if a & order != 0 {
            a ^= poly;
        }
        b >>= 1;
    }
    r
}
fn mul(a: u32, b: u32) -> u32 {
    product(a, b, 4, 7)
}
fn block(z: u32, x: u32, u: u32) -> u32 {
    let (lo, hi) = (z & 1, z >> 1);
    ((lo * x) ^ (hi * u)) + 4 * ((hi * x) ^ ((lo ^ hi) * u))
}
pub fn extension(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "code,space,rank0,rank1,restriction,stable")?;
    for m in 0..256 {
        let (a, b, c, d) = (m % 4, (m / 4) % 4, (m / 16) % 4, m / 64);
        for k in -3..4 {
            let mut space = Vec::new();
            for i in 0..if k == -3 { 1 } else { 4 } {
                for j in 0..if k == -2 { 4 } else { 1 } {
                    space.push(if k < 0 { (i, j) } else { (mul(i, k as u32), i) });
                }
            }
            let mut base = BTreeSet::new();
            let mut conjugate = BTreeSet::new();
            let mut reg = BTreeSet::new();
            for &(x, y) in &space {
                let pair = |a, b, c, d| (mul(a, x) ^ mul(b, y), mul(c, x) ^ mul(d, y));
                base.insert(pair(a, b, c, d));
                conjugate.insert(pair(mul(a, a), mul(b, b), mul(c, c), mul(d, d)));
                for &(u, v) in &space {
                    reg.insert((
                        block(a, x, u) ^ block(b, y, v),
                        block(c, x, u) ^ block(d, y, v),
                    ));
                }
            }
            let (r, s, g) = (
                degree(base.len(), 4),
                degree(conjugate.len(), 4),
                degree(reg.len(), 4),
            );
            assert!(g == r + s && (k > 1 || r == s));
            writeln!(out, "{m},{k},{r},{s},{g},{}", u8::from(k <= 1))?;
        }
    }
    Ok(())
}

/// Arithmetic sanity table. Different operations on the same labels are distinct data.
pub fn arithmetic(out: &mut impl Write) -> io::Result<()> {
    writeln!(
        out,
        "n,a,b,ring_sum,ring_mul,field_sum,field_mul,trop_sum,trop_mul,bit_sum,bit_mul"
    )?;
    for (n, poly) in [(1, 3), (2, 7), (3, 11), (4, 19), (8, 285)] {
        let order = 1u32 << n;
        for x in 0..order {
            for y in 0..order {
                writeln!(
                    out,
                    "{n},{x},{y},{},{},{},{},{},{},{},{}",
                    (x + y) % order,
                    (x * y) % order,
                    x ^ y,
                    product(x, y, order, poly),
                    x.min(y),
                    x + y,
                    u8::from(x != 0 || y != 0),
                    u8::from(x != 0 && y != 0)
                )?;
            }
        }
    }
    Ok(())
}
