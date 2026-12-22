//! Print one of the finite integer tables, or evaluate one hand-picked row.
mod ceilings;
mod comparisons;
mod experiments;
use beyond_fixed_marks_controls::Plane;
use std::collections::BTreeSet;
use std::io::{self, Write};

fn emit(out: &mut impl Write, x: Plane, m: u32, a: u32, b: u32, d: u32) -> io::Result<()> {
    let v = x.census([a, b], d).map_err(io::Error::other)?;
    writeln!(
        out,
        "{m},{},{a},{b},{d},{},{},{},{}",
        x.mask(),
        v.image,
        v.kernel,
        v.join,
        v.cut
    )
}

fn rows(out: &mut impl Write, args: &[String]) -> io::Result<()> {
    writeln!(out, "modulus,mask,a,b,step,projection,fibre,join,cut")?;
    if !args.is_empty() {
        let parsed: Result<Vec<u32>, _> = args.iter().map(|s| s.parse()).collect();
        let values = parsed.map_err(|_| io::Error::other("expected nonnegative integers"))?;
        let &[m, x, y, z, w, a, b, d] = values.as_slice() else {
            return Err(io::Error::other("row requires m x y z w a b d"));
        };
        let s = Plane::span(m, [x, y], [z, w]).map_err(io::Error::other)?;
        return emit(out, s, m, a, b, d);
    }
    for m in [2, 3, 4, 5, 7, 8] {
        for x in Plane::spans(m).map_err(io::Error::other)? {
            for a in 0..m {
                for b in 0..m {
                    for d in 1..=m {
                        if m.is_multiple_of(d) {
                            emit(out, x, m, a, b, d)?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn contains(p: i32, l: i32, x: i32, y: i32) -> bool {
    if l == -1 {
        return x == 0 && y == 0;
    }
    if l == p {
        return x == 0;
    }
    l == p + 1 || l * x % p == y
}

fn matrices(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "p,a,b,c,d,line,image,kernel,intersection,pull,pairs")?;
    for p in [2_i32, 3, 5, 7] {
        for i in 0..p.pow(4) {
            let (a, b, c, d) = (i / p.pow(3), i / (p * p) % p, i / p % p, i % p);
            let values: Vec<_> = (0..p * p)
                .map(|j| {
                    let (x, y) = (j / p, j % p);
                    ((a * x + b * y) % p, (c * x + d * y) % p)
                })
                .collect();
            let kernel = values.iter().filter(|&&z| z == (0, 0)).count();
            let image: BTreeSet<_> = values.iter().copied().collect();
            for l in -1..=p + 1 {
                let inside = |&&(x, y): &&(i32, i32)| contains(p, l, x, y);
                let inter = image.iter().filter(inside).count();
                let mut pre = 0;
                let mut pairs = 0;
                for _ in values.iter().filter(inside) {
                    pre += 1;
                    pairs += values.iter().filter(inside).count();
                }
                assert_eq!(kernel * inter, pre);
                assert_eq!(pairs, pre * pre);
                writeln!(
                    out,
                    "{p},{a},{b},{c},{d},{l},{},{kernel},{inter},{pre},{pairs}",
                    image.len()
                )?;
            }
        }
    }
    Ok(())
}

fn flags(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "prime,code,a,b,c,d,e,f,first,second,third,rank,kernel")?;
    for p in [2_i32, 3, 5, 7, 11] {
        for code in 0..731 {
            let mut k = code;
            let mut t = [[0; 2]; 3];
            for v in t.iter_mut().flatten() {
                *v = k % 3 - 1;
                k /= 3;
            }
            if code == 729 {
                t = [[1, 1], [1, -1], [0, 2]];
            }
            if code == 730 {
                t = [[p, 0], [0, 1], [1, p]];
            }
            let value = |[a, b]: [i32; 2], [x, y]: [i32; 2]| (a * x + b * y).rem_euclid(p);
            let mut ker: Vec<_> = (0..p * p).map(|i| [i / p, i % p]).collect();
            let image: BTreeSet<_> = ker.iter().map(|&x| t.map(|row| value(row, x))).collect();
            write!(out, "{p},{code}")?;
            for [a, b] in t {
                write!(out, ",{a},{b}")?;
            }
            let mut rank = 0;
            for u in t {
                let before = ker.len();
                let mut seen = BTreeSet::new();
                ker.retain(|&v| {
                    let y = value(u, v);
                    seen.insert(y);
                    y == 0
                });
                assert_eq!(ker.len() * seen.len(), before);
                assert!(seen.len() == 1 || seen.len() == p as usize);
                let visible = u32::from(seen.len() > 1);
                write!(out, ",{visible}")?;
                rank += visible;
            }
            assert_eq!(image.len() * ker.len(), (p * p) as usize);
            writeln!(out, ",{rank},{}", ker.len())?;
        }
    }
    Ok(())
}

fn cyclic(m: i32, n: i32) -> (usize, Vec<bool>) {
    let mut image = vec![false; m as usize];
    let mut kernel = 0;
    for x in 0..m {
        let y = (x * n).rem_euclid(m);
        kernel += usize::from(y == 0);
        image[y as usize] = true;
    }
    assert_eq!(kernel * card(&image), m as usize);
    (kernel, image)
}
fn card(mask: &[bool]) -> usize {
    mask.iter().filter(|&&x| x).count()
}

fn powers(out: &mut impl Write, wide: bool) -> io::Result<()> {
    if wide {
        writeln!(out, "p,r,n,modulus,kernel,cokernel")?;
    } else {
        writeln!(out, "p,k,n,modulus,kernel,image,index")?;
    }
    let bound = if wide { 128 } else { 30 };
    for p in [2, 3, 5, 7, 11, 13] {
        if !wide && p > 7 {
            break;
        }
        let mut m = p;
        for r in 1..=15 {
            if m > 32768 || (!wide && r > 4) {
                break;
            }
            for n in -bound..=bound {
                let (ker, image) = cyclic(m, n);
                let sz = card(&image);
                let loss = m as usize / sz;
                write!(out, "{p},{r},{n},{m},{ker},")?;
                if !wide {
                    write!(out, "{sz},")?;
                }
                writeln!(out, "{loss}")?;
            }
            m *= p;
        }
    }
    Ok(())
}

fn degree(mut v: usize, p: i32) -> u32 {
    let mut d = 0;
    assert!(v > 0);
    while v > 1 {
        assert!(v.is_multiple_of(p as usize));
        v /= p as usize;
        d += 1;
    }
    d
}

fn profiles(out: &mut impl Write, mode: &str) -> io::Result<()> {
    writeln!(
        out,
        "{}",
        match mode {
            "support" => "prime,q,n,t,hits,visible,proper",
            "identity" => "prime,n,t,a,b,lhs,rhs",
            _ => "prime,q,n,t,primary_k,primary_c,extra_k,extra_c",
        }
    )?;
    for p in [2_i32, 3, 5, 7, 11] {
        let q = if p == 2 { 3 } else { 2 };
        for n in 1..=4 {
            for t in -12..=12 {
                let m = p.pow(n);
                if mode == "identity" {
                    for a in 0..=n {
                        for b in 0..=n {
                            let (dx, dy) = (p.pow(a), p.pow(b));
                            let mut classes = vec![false; dy as usize];
                            let mut k = 0;
                            for x in (0..m).step_by(dx as usize) {
                                let z = (t * x).rem_euclid(m) % dy;
                                classes[z as usize] = true;
                                k += usize::from(z == 0);
                            }
                            let left = degree(card(&classes), p);
                            let right = degree((m / dx) as usize / k, p);
                            assert_eq!(left, right);
                            writeln!(out, "{p},{n},{t},{a},{b},{left},{right}")?;
                        }
                    }
                    continue;
                }
                let (k, image) = cyclic(m, t);
                let (e, side) = cyclic(q, t);
                if mode == "support" {
                    let mut visible = 0;
                    let mut hits = 0;
                    for &x in &image {
                        visible += i32::from(x && side[0]);
                        for &y in &side {
                            hits += i32::from(x && y);
                        }
                    }
                    writeln!(
                        out,
                        "{p},{q},{n},{t},{hits},{visible},{}",
                        i32::from(hits < m * q)
                    )?;
                } else {
                    writeln!(
                        out,
                        "{p},{q},{n},{t},{},{},{},{}",
                        degree(k, p),
                        degree(m as usize / card(&image), p),
                        degree(e, q),
                        degree(q as usize / card(&side), q)
                    )?;
                }
            }
        }
    }
    Ok(())
}

fn run(args: &[String]) -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    match args {
        [mode] if mode == "profiles" => ceilings::profiles(&mut out)?,
        [mode] if mode == "patches" => ceilings::patches(&mut out)?,
        [mode] if mode == "depth" => comparisons::depth(&mut out)?,
        [mode] if mode == "interval" => comparisons::interval(&mut out)?,
        [mode] if mode == "extension" => comparisons::extension(&mut out)?,
        [mode] if mode == "arithmetic" => comparisons::arithmetic(&mut out)?,
        [mode] if mode == "grids" => experiments::grids(&mut out)?,
        [mode] if mode == "lengths" => experiments::lengths(&mut out)?,
        [mode, rest @ ..] if mode == "menu" => experiments::menu(&mut out, rest)?,
        [mode] if mode == "matrix" => matrices(&mut out)?,
        [mode] if mode == "flags" => flags(&mut out)?,
        [mode] if mode == "rows" => rows(&mut out, &[])?,
        [mode] if mode == "powers" || mode == "scalar" => powers(&mut out, mode == "powers")?,
        [mode] if matches!(mode.as_str(), "cyclic" | "identity" | "support") => {
            profiles(&mut out, mode)?
        }
        [mode, rest @ ..] if mode == "row" && rest.len() == 8 => rows(&mut out, rest)?,
        _ => {
            return Err(io::Error::other(
                "choose grids, lengths, profiles, patches, menu p [n ...], depth, interval, extension, arithmetic, powers, scalar, matrix, flags, rows, cyclic, identity, support or row m x y z w a b d",
            ));
        }
    }
    out.flush()
}

fn main() {
    if let Err(e) = run(&std::env::args().skip(1).collect::<Vec<_>>()) {
        eprintln!("{e}");
        std::process::exit(2);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_and_zero_multipliers() {
        let (a, i) = cyclic(8, -4);
        assert_eq!((a, card(&i)), (4, 2));
        assert_eq!(cyclic(9, 0).0, 9);
        assert_eq!(degree(27, 3), 3);
    }

    #[test]
    #[should_panic]
    fn reject_mixed_base() {
        degree(6, 2);
    }
}
