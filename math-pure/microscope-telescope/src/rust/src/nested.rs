//! Two nested comparison spaces. Each nonzero four-bit word encodes
//! one vector with entries 0 or 1 in the ordered basis a,b,c,d.
//! Compute the full image from these vectors even in the tilted sector.
use super::{
    Address,
    critical::{MASSES, cells, scan},
    image_growth, length,
};
use std::collections::BTreeMap;

type Basis = Vec<u8>;
type Rows = [Basis; 4];
type Model = BTreeMap<Rows, u64>;
const A: u8 = 1;
const B: u8 = 2;
const C: u8 = 4;
const D: u8 = 8;
const REFERENCE: [u8; 2] = [A + B, C + D];

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Pairs,
    Ordinary,
    Tilted,
}
use Kind::*;

fn vector(code: u8) -> Vec<i64> {
    (0..4).map(|j| i64::from((code >> j) & 1)).collect()
}
fn span(groups: &[&[u8]]) -> u64 {
    let matrix = groups
        .iter()
        .flat_map(|g| g.iter().copied())
        .map(vector)
        .collect();
    u64::from(length(matrix, 1))
}

fn meet(a: &[u8], b: &[u8]) -> u64 {
    span(&[a]) + span(&[b]) - span(&[a, b])
}
fn measure(model: &Model, h: u32, a: &Address<'_>) -> u64 {
    assert!(a.anchor);
    let size = 4 * (a.panel.len() + 1);
    model
        .iter()
        .map(|(bases, n)| {
            let mut input = Vec::new();
            let ids = std::iter::once(0).chain(a.panel.bytes().map(|b| 1 + usize::from(b - b'X')));
            for (r, id) in ids.enumerate() {
                for &column in &bases[id] {
                    let mut v = vec![0; size];
                    v[r * 4..(r + 1) * 4].copy_from_slice(&vector(column));
                    input.push(v);
                }
            }
            n * u64::from(image_growth(h, a, 4, input))
        })
        .sum()
}

fn positives(kind: Kind, bits: [u8; 3], level: u8) -> [Basis; 3] {
    let [i, j, k] = bits.map(|t| t > level);
    let kept = |x, b, y, d| {
        [(x, b), (y, d)]
            .into_iter()
            .filter_map(|(v, on): (u8, bool)| on.then_some(v))
            .collect()
    };
    let y = kept(C, j, D, j);
    match kind {
        Pairs => [kept(B, i, C, i), y, kept(B, j, D, i)],
        Ordinary => [kept(A, j, D, i), y, kept(B, j, D, k)],
        Tilted => [kept(A, j, D, i), y, kept(A + C, j, D, k)],
    }
}

// Return the ranks of the join, both auxiliary cuts, six central and two mixed meets.
fn calibration(kind: Kind, central: &[Basis; 3], raised_x: &[u8], tag: bool) -> [u64; 11] {
    let (small, large) = match kind {
        Pairs => (if tag { vec![B, C, D] } else { vec![] }, vec![B, C, D]),
        Ordinary => (vec![D], if tag { vec![D] } else { vec![A, B, C, D] }),
        Tilted => (vec![D], vec![A, C, D]),
    };
    assert_eq!(span(&[&small, &large]), span(&[&large]));
    let [x, y, z] = central;
    let mut result = [
        span(&[x, y, z]),
        span(&[&small]),
        span(&[&large]),
        0,
        0,
        0,
        0,
        0,
        0,
        meet(&small, raised_x),
        meet(&large, raised_x),
    ];
    for (i, row) in central.iter().enumerate() {
        result[3 + i] = meet(&small, row);
        result[6 + i] = meet(&large, row);
    }
    result
}

fn build(a: u64, b: u64, tilt: bool) -> ([Model; 4], u64, [u64; 11]) {
    let total = 72 * b.pow(3) * 12 * b;
    let mut models: [Model; 4] = std::array::from_fn(|_| Model::new());
    let mut check = [0; 11];
    let table = cells(a, b, true);
    for (&letters, &multiplicity) in &table {
        let options = match letters {
            [1..=2, 1..=2, 0] => vec![(Pairs, 2)],
            [1..=2, 1..=2, 1..=2] => vec![(Ordinary, 1), (if tilt { Tilted } else { Ordinary }, 1)],
            _ => continue,
        };
        for (kind, copies) in options {
            let w = multiplicity * copies;
            let centre = positives(kind, letters, 0);
            let top = positives(kind, letters, 1);
            for (u, v) in centre.iter().zip(&top) {
                assert_eq!(span(&[u, v]), span(&[u]));
            }
            for (tag, count) in [(false, 1), (true, 2)] {
                let ranks = calibration(kind, &centre, &top[0], tag);
                for (x, y) in check.iter_mut().zip(ranks) {
                    *x += w * 2 * b * count * y;
                }
            }
            for side in [[A, C], [B, D]] {
                for (keep, count) in [(false, b - 2 * a), (true, 2 * a)] {
                    if count == 0 {
                        continue;
                    }
                    for (level, [x, y, z]) in [&centre, &top].into_iter().enumerate() {
                        let other = if level == 0 || keep {
                            side.to_vec()
                        } else {
                            vec![]
                        };
                        for (n, last) in [other, z.clone()].into_iter().enumerate() {
                            let rows = [REFERENCE.to_vec(), x.clone(), y.clone(), last];
                            assert_eq!(meet(&rows[0], x), 0);
                            assert_eq!(meet(&rows[0], &rows[3]), 0);
                            assert_eq!(2 * meet(&rows[0], y), span(&[y]));
                            *models[2 * n + level].entry(rows).or_default() += w * count * 3;
                        }
                    }
                }
            }
        }
    }
    for model in &models {
        assert_eq!(4 * model.values().sum::<u64>(), total);
    }
    (models, total, check)
}

pub fn nested_table() -> String {
    let mut out = String::from(
        "p\th\tpanel\tk\ti\tj\tD\tA0\tAp\tB0\tBp\tjoin\tH1\tH2\tH1X\tH1Y\tH1Z\tH2X\tH2Y\tH2Z\tH1Xp\tH2Xp\n",
    );
    for (a, b) in MASSES {
        let (models, total, ranks) = build(a, b, true);
        let extra = ranks.map(|x| format!("\t{x}")).concat();
        scan(&mut out, (a, b), total, &extra, |h, addr| {
            models.each_ref().map(|m| measure(m, h, addr))
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn removing_the_tilt_invalidates_the_second_cut() {
        for (a, b) in MASSES {
            let (_, total, measured) = build(a, b, true);
            let (_, _, wrong) = build(a, b, false);
            assert_eq!(
                measured[..9],
                [30, 12, 24, 10, 10, 10, 16, 16, 16].map(|i| i * (total / 36))
            );
            assert_eq!(3 * (measured[10] - measured[9]), (total / b) * a);
            assert_eq!(wrong[0], 11 * (total / 12));
            assert_ne!(wrong[2], measured[2]);
        }
    }
}
