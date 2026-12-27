//! Finite local controls. Compute image lengths from generators over Z/(3^k).
//! The code does not use a formula for the rank of a suffix or a triple.

use std::collections::BTreeMap;
mod critical;
mod nested;
pub use critical::critical_table;
pub use nested::nested_table;

/// Number of axes before normalization.
pub const AXES: u32 = 1536;

/// The paired sectors have at most two axes. Each mask denotes a collection
/// of coordinate generators, except for the reference, which is one vector.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Block {
    width: usize,
    reference: u8,
    masks: [u8; 3],
}

fn blocks(d: u32, raised: bool) -> BTreeMap<Block, u32> {
    let mut weights = BTreeMap::new();
    for tags in 0..64 {
        let keep = |axis: usize| !raised || (tags >> (2 * axis)) & 3 == 0;
        for y in [false, true] {
            let even_xz = if y { d } else { 6 - d };
            // Sectors (X,Z) = 00, 11, and the linked 01 and 10.
            for (width, reference, x, z, count) in [
                (1, 1, 0, 0, even_xz),
                (1, 0, 1, 1, even_xz),
                (2, 3, 2, 1, 6 - even_xz),
            ] {
                if count == 0 {
                    continue;
                }
                let masks = [
                    if keep(0) { x } else { 0 },
                    if y && keep(1) { (1 << width) - 1 } else { 0 },
                    if keep(2) { z } else { 0 },
                ];
                *weights
                    .entry(Block {
                        width,
                        reference,
                        masks,
                    })
                    .or_default() += count;
            }
        }
    }
    assert_eq!(
        weights.iter().map(|(b, n)| b.width as u32 * n).sum::<u32>(),
        AXES
    );
    weights
}

/// Length is log base three of the size of the generated subgroup.
/// Choose a least-valuation entry, clear the rest of that coordinate,
/// then work in the remaining rows and coordinates. Its ideal divides
/// every remaining entry, so clearing the rest of the pivot generator
/// by a coordinate change leaves the smaller problem untouched.
fn length(mut generators: Vec<Vec<i64>>, k: u32) -> u32 {
    let modulus = 3_i64.pow(k);
    let width = generators.first().map_or(0, Vec::len);
    for row in &mut generators {
        assert_eq!(row.len(), width);
        for x in row {
            *x = x.rem_euclid(modulus);
        }
    }
    let mut total = 0;
    for start in 0..generators.len().min(width) {
        let mut pivot = (k, 0, 0);
        for (r, row) in generators.iter().enumerate().skip(start) {
            for (c, &x) in row.iter().enumerate().skip(start) {
                if x == 0 {
                    continue;
                }
                let mut v = 0;
                let mut x = x;
                while x % 3 == 0 {
                    v += 1;
                    x /= 3;
                }
                if v < pivot.0 {
                    pivot = (v, r, c);
                }
            }
        }
        let (v, r, c) = pivot;
        if v == k {
            break;
        }
        generators.swap(start, r);
        for row in &mut generators {
            row.swap(start, c);
        }
        let divisor = 3_i64.pow(v);
        let unit = generators[start][start] / divisor;
        let inverse = (1..modulus)
            .find(|a| unit * a % modulus == 1)
            .expect("unit inverse");
        let (used, tail) = generators.split_at_mut(start + 1);
        let first = &mut used[start];
        for a in &mut first[start..] {
            *a = (*a * inverse) % modulus;
        }
        for row in tail {
            let factor = row[start] / divisor;
            for (x, &p) in row[start..].iter_mut().zip(&first[start..]) {
                *x = (*x - factor * p).rem_euclid(modulus);
            }
        }
        total += k - v;
    }
    total
}

#[derive(Clone)]
struct Address<'a> {
    panel: &'a str,
    anchor: bool,
    k: u32,
    i: usize,
    j: usize,
}

fn coordinate(m: usize, w: usize, row: usize, axis: usize, coefficient: i64) -> Vec<i64> {
    let mut g = vec![0; m * w];
    g[row * w + axis] = coefficient;
    g
}

fn contribution(b: Block, h: u32, a: &Address<'_>) -> u32 {
    let w = b.width;
    let m = a.panel.len() + usize::from(a.anchor);
    let mut actual = Vec::new();
    if a.anchor && b.reference != 0 {
        let mut g = vec![0; m * w];
        for (axis, x) in g.iter_mut().take(w).enumerate() {
            *x = i64::from((b.reference >> axis) & 1);
        }
        actual.push(g);
    }
    for (r, mark) in a.panel.bytes().enumerate() {
        let mask = b.masks[usize::from(mark - b'X')];
        for axis in 0..w {
            if mask & (1 << axis) != 0 {
                actual.push(coordinate(m, w, r + usize::from(a.anchor), axis, 1));
            }
        }
    }
    image_growth(h, a, w, actual)
}

fn image_growth(h: u32, a: &Address<'_>, w: usize, mut actual: Vec<Vec<i64>>) -> u32 {
    let m = a.panel.len() + usize::from(a.anchor);
    // Insert the actual columns, even those which become zero on reduction.
    for r in 0..a.j.min(m) {
        for axis in 0..w {
            actual.push(coordinate(m, w, r, axis, 3_i64.pow(h)));
        }
    }
    if a.j == m + 1 {
        for axis in 0..w {
            let mut g = vec![0; m * w];
            for r in 0..m {
                g[r * w + axis] = 3_i64.pow(h - 1);
            }
            actual.push(g);
        }
    }
    let denominator = length(actual.clone(), a.k);
    // The rational columns span the first i rows, then the entire product.
    for r in 0..a.i.min(m) {
        for axis in 0..w {
            actual.push(coordinate(m, w, r, axis, 1));
        }
    }
    length(actual, a.k) - denominator
}

/// Return one TSV table. The unanchored rows give a separate failure control.
/// These small models use only the two masses and depths specified in the text.
pub fn table() -> String {
    use std::fmt::Write as _;
    let mut output = String::from("h\td\traised\tanchor\tpanel\tk\ti\tj\tunits\n");
    for h in [2, 3] {
        for d in 3..=6 {
            for raised in [false, true] {
                let weights = blocks(d, raised);
                let mut emit = |a: Address<'_>| {
                    let size: u32 = weights
                        .iter()
                        .map(|(&b, n)| contribution(b, h, &a) * n)
                        .sum();
                    let panel = if a.panel.is_empty() { "-" } else { a.panel };
                    writeln!(
                        output,
                        "{h}\t{d}\t{raised}\t{}\t{panel}\t{}\t{}\t{}\t{size}",
                        a.anchor, a.k, a.i, a.j
                    )
                    .expect("write a string");
                };
                for mask in 0..8 {
                    let panel: String = "XYZ"
                        .chars()
                        .enumerate()
                        .filter_map(|(j, x)| (mask & (1 << j) != 0).then_some(x))
                        .collect();
                    let last = panel.len() + 2;
                    for k in 1..=h {
                        for j in 0..=last {
                            for i in 0..=j {
                                emit(Address {
                                    panel: &panel,
                                    anchor: true,
                                    k,
                                    i,
                                    j,
                                });
                            }
                        }
                    }
                }
                emit(Address {
                    panel: "XYZ",
                    anchor: false,
                    k: h,
                    i: 4,
                    j: 4,
                });
            }
        }
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn check_small_matrices_by_enumeration() {
        for k in [1, 2] {
            let n = 3_i64.pow(k);
            for code in 0..n.pow(4) {
                let (a, b, c, d) = (
                    code % n,
                    (code / n) % n,
                    (code / n / n) % n,
                    code / n / n / n,
                );
                let mut image = BTreeSet::new();
                for x in 0..n {
                    for y in 0..n {
                        image.insert(((a * x + c * y) % n, (b * x + d * y) % n));
                    }
                }
                assert_eq!(
                    3_usize.pow(length(vec![vec![a, b], vec![c, d]], k)),
                    image.len()
                );
            }
        }
    }

    #[test]
    fn zero_and_unequal_pivots() {
        assert_eq!(length(Vec::new(), 3), 0);
        assert_eq!(length(vec![vec![0, 0], vec![27, -27]], 3), 0);
        assert_eq!(length(vec![vec![0, 9], vec![3, 6], vec![-6, 6]], 3), 3);
        assert_eq!(length(vec![vec![3, 3], vec![6, 6]], 2), 1);
    }

    #[test]
    fn central_reference_and_positive_dimensions() {
        for d in 3..=6 {
            for raised in [false, true] {
                let weights = blocks(d, raised);
                let sum = |f: fn(&Block) -> u32| weights.iter().map(|(b, n)| n * f(b)).sum::<u32>();
                assert_eq!(sum(|b| u32::from(b.reference != 0)), AXES / 2);
                assert_eq!(
                    sum(|b| b.masks[0].count_ones()),
                    if raised { AXES / 8 } else { AXES / 2 }
                );
                assert_eq!(
                    sum(|b| (b.masks[0] & b.masks[2]).count_ones()),
                    if raised { AXES / 64 } else { AXES / 4 }
                );
                assert_eq!(
                    sum(|b| (b.masks[0] & b.masks[1] & b.masks[2]).count_ones()),
                    if raised { d } else { 64 * d }
                );
            }
        }
    }
}
