//! Independent finite models of two columns and of a sum of thin patches.
use super::degree;
use std::collections::BTreeSet;
use std::io::{self, Write};

/// Directed charges in half units, obtained by intersecting actual cyclic subgroups.
fn chain(p: i32, h: u32) -> Vec<Vec<u32>> {
    let groups: Vec<BTreeSet<i32>> = (0..=h)
        .map(|j| (0..p.pow(h)).step_by(p.pow(h - j) as usize).collect())
        .collect();
    groups
        .iter()
        .map(|x| {
            groups
                .iter()
                .map(|z| {
                    let intersection = x.intersection(z).count();
                    assert!(x.len().is_multiple_of(intersection));
                    degree(x.len() / intersection, p)
                })
                .collect()
        })
        .collect()
}

type Pair = (usize, usize);
fn records(steps: &[Vec<u32>], x: Pair, w: usize) -> Vec<u32> {
    let mut costs = Vec::new();
    for u in 0..=w {
        for v in 0..=w {
            costs.push(steps[x.0][u] + steps[x.1][v]);
        }
    }
    costs
}

fn best(xs: &[u32], ys: &[u32]) -> u32 {
    assert_eq!(xs.len(), ys.len());
    xs.iter()
        .zip(ys)
        .map(|(a, b)| a.saturating_sub(*b))
        .max()
        .unwrap()
}

pub fn profiles(out: &mut impl Write) -> io::Result<()> {
    writeln!(
        out,
        "prime,height,ceiling,x1,x2,y1,y2,excess_x,excess_y,same,best_xy,best_yx"
    )?;
    for p in [2, 3, 5] {
        for h in 0..=4 {
            let steps = chain(p, h);
            let h = h as usize;
            for w in 0..=h {
                let inputs: Vec<_> = (0..=h)
                    .flat_map(|a| (0..=h).map(move |b| (a, b)))
                    .map(|x| (x, records(&steps, x, w)))
                    .collect();
                for ((a, b), xs) in &inputs {
                    for ((c, d), ys) in &inputs {
                        let ex = xs.last().unwrap();
                        let ey = ys.last().unwrap();
                        let same = u32::from(xs == ys);
                        let xy = best(xs, ys);
                        let yx = best(ys, xs);
                        writeln!(
                            out,
                            "{p},{h},{w},{a},{b},{c},{d},{ex},{ey},{same},{xy},{yx}"
                        )?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Allocate equal columns. A patch either starts at zero or on unused columns.
fn heights(h: usize, nested: bool) -> Vec<usize> {
    let mut size = 1;
    for j in 1..=h {
        let unit = j * (1 << j);
        let base = size;
        while size % unit != 0 {
            size += base;
        }
    }
    let mut cells = vec![0; size];
    let mut start = 0;
    for j in 1..=h {
        let end = start + size / (j * (1 << j));
        cells[start..end].fill(j);
        if !nested {
            start = end;
        }
    }
    cells
}

pub fn patches(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "last,nested,ceiling,columns,above,guaranteed,reserved")?;
    for h in 1..=8 {
        for m in 0..=1 {
            let stack = heights(h, m == 1);
            let size = stack.len();
            for w in 0..=h {
                let mut above = 0;
                for &v in &stack {
                    for row in 1..=v {
                        if row > w {
                            above += 1;
                        }
                    }
                }
                let guaranteed = if w < h {
                    size / ((w + 1) * (1 << (w + 1)))
                } else {
                    0
                };
                let reserved = size / (1 << w) - size / (1 << h);
                assert!((guaranteed..=reserved).contains(&above));
                writeln!(out, "{h},{m},{w},{size},{above},{guaranteed},{reserved}")?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn first_and_second_reading() {
        for w in 0..=3 {
            let steps = chain(3, (w + 2) as u32);
            for c in 0..=w + 2 {
                let x = records(&steps, (w + 1, w + 1), c);
                let y = records(&steps, (w + 2, w), c);
                assert_eq!(x == y, c <= w);
                assert_eq!(best(&x, &y), u32::from(c > w + 1));
                assert_eq!(best(&y, &x), u32::from(c > w));
            }
        }
    }
    #[test]
    fn saving_by_overlap() {
        let d = heights(3, false);
        let m = heights(3, true);
        assert_eq!(d.len(), 24);
        assert_eq!(d.iter().sum::<usize>(), 21);
        assert_eq!(m.iter().sum::<usize>(), 16);
        assert_eq!(m.iter().filter(|&&v| v > 2).count(), 1);
    }
}
