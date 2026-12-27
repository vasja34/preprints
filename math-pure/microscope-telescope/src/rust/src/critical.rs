//! Independent integer witnesses for sharp separation. The allocation of
//! two-level atoms differs from the continuous table used by Python.
use super::{Address, Block, contribution};
use std::collections::BTreeMap;
use std::fmt::Write as _;

// The last two masses straddle the critical root on a thousandth grid.
pub(super) const MASSES: [(u64, u64); 10] = [
    (1, 16),
    (1, 8),
    (1, 5),
    (7, 30),
    (1, 4),
    (1, 3),
    (2, 5),
    (1, 2),
    (233, 1000),
    (117, 500),
];

type Cell = [u8; 3];
type Cells = BTreeMap<Cell, u64>;
type Geometry = BTreeMap<Block, u64>;

pub(super) fn cells(a: u64, b: u64, parity: bool) -> Cells {
    assert!(0 < a && 2 * a <= b && b <= 1000);
    // Divisibility by three is needed for the allocation within 111.
    let total = 72 * b.pow(3);
    let one = 72 * a * b * b;
    let two = 72 * a * a * b;
    let cube = 72 * a.pow(3);
    let three = if parity {
        two.min(cube + total / 24)
    } else {
        cube
    };
    let pair_only = two - three;
    let mixed_only = one / 2 - two;
    // Allocate as much of the overlap as the 111 sector permits.
    let common = mixed_only.min((total / 6 - three) / 3);
    let both = pair_only.min(common);
    let in_one = three + common + both;
    let in_two = pair_only - both;
    let single = mixed_only - common;
    let mass = [b, b - 2 * a, 2 * a];
    let mut table = Cells::new();
    for code in 0..27u8 {
        let cell = [code / 9, (code / 3) % 3, code % 3];
        let central = cell.iter().filter(|&&r| r > 0).count();
        let high = cell.iter().filter(|&&r| r == 2).count();
        let weight = if !parity {
            9 * cell.iter().map(|&c| mass[c as usize]).product::<u64>()
        } else {
            match (central, high) {
                (0, 0) => total / 12,
                (1, 0) => total / 6 - in_one,
                (1, 1) => in_one,
                (2, 0) => total / 12 - in_two - 2 * single,
                (2, 1) => single,
                (2, 2) => in_two,
                (3, 0) => total / 6 - three - 3 * common,
                (3, 1) => common - both,
                (3, 2) => both,
                (3, 3) => three,
                _ => unreachable!(),
            }
        };
        if weight > 0 {
            table.insert(cell, weight);
        }
    }
    assert_eq!(table.values().sum::<u64>(), total);
    assert_eq!(table[&[2, 2, 2]], three);
    let mut centre = 0;
    for (c, n) in &table {
        if !c.contains(&0) {
            centre += n;
        }
    }
    assert_eq!(centre, if parity { total / 6 } else { total / 8 });
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        for u in 0..=2 {
            for v in 0..=2 {
                let got = table
                    .iter()
                    .filter(|(c, _)| c[i] == u && c[j] == v)
                    .map(|(_, n)| n)
                    .sum::<u64>();
                assert_eq!(got, 18 * b * mass[u as usize] * mass[v as usize]);
            }
        }
    }
    table
}

// Match opposite central X and Z in the same Y level. The same
// pair of axes is used before and after moving any threshold.
fn planes(table: &Cells) -> [Geometry; 2] {
    let mut linked = [Geometry::new(), Geometry::new()];
    for y in 0..=2 {
        for z in [false, true] {
            let side = |x: bool| {
                table
                    .iter()
                    .filter(|(c, _)| (c[0] > 0) == x && c[1] == y && (c[2] > 0) == (z == x))
                    .map(|(&c, &n)| (c, n))
                    .collect::<Vec<_>>()
            };
            let (mut left, mut right) = (side(true), side(false));
            while let (Some(&(lo, a)), Some(&(hi, b))) = (left.last(), right.last()) {
                let amount = a.min(b);
                for (raised, out) in linked.iter_mut().enumerate() {
                    let mask = |i: usize| {
                        u8::from(lo[i] > raised as u8) + 2 * u8::from(hi[i] > raised as u8)
                    };
                    *out.entry(Block {
                        width: 2,
                        reference: 3,
                        masks: [mask(0), mask(1), mask(2)],
                    })
                    .or_default() += amount;
                }
                for group in [&mut left, &mut right] {
                    let last = group.last_mut().expect("paired axes");
                    last.1 -= amount;
                    if last.1 == 0 {
                        group.pop();
                    }
                }
            }
            assert!(left.is_empty() && right.is_empty());
        }
    }
    linked
}

fn measured(geometry: &Geometry, h: u32, addr: &Address<'_>) -> u64 {
    geometry
        .iter()
        .map(|(&block, &mult)| u64::from(contribution(block, h, addr)) * mult)
        .sum()
}

/// The columns A0, Ap, B0, Bp are individual image lengths for checking
/// the two sums. The observer in the theorem does not receive them.
pub fn critical_table() -> String {
    let mut out = String::from("p\th\tpanel\tk\ti\tj\tD\tA0\tAp\tB0\tBp\n");
    for (a, b) in MASSES {
        let total = 72 * b.pow(3);
        let [a0, ap] = planes(&cells(a, b, false));
        let [b0, bp] = planes(&cells(a, b, true));
        scan(&mut out, (a, b), total, "", |h, a| {
            [&a0, &ap, &b0, &bp].map(|g| measured(g, h, a))
        });
    }
    out
}

pub(super) fn scan(
    out: &mut String,
    (a, b): (u64, u64),
    total: u64,
    extra: &str,
    read: impl Fn(u32, &Address<'_>) -> [u64; 4],
) {
    for h in [2, 3] {
        for panel in ["", "X", "Y", "Z", "XY", "XZ", "YZ", "XYZ"] {
            let last = panel.len() + 2;
            for k in 1..=h {
                for i in 0..=last {
                    for j in i..=last {
                        let addr = Address {
                            panel,
                            anchor: true,
                            k,
                            i,
                            j,
                        };
                        let [x, y, z, w] = read(h, &addr);
                        let title = if panel.is_empty() { "-" } else { panel };
                        writeln!(
                                out,
                                "{a}/{b}\t{h}\t{title}\t{k}\t{i}\t{j}\t{total}\t{x}\t{y}\t{z}\t{w}{extra}"
                            )
                            .expect("write a string");
                    }
                }
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn two_level_margins() {
        for b in 2..=48 {
            for a in 1..=b / 2 {
                for parity in [true, false] {
                    let g = planes(&cells(a, b, parity));
                    for flags in g {
                        assert_eq!(flags.values().sum::<u64>(), 36 * b.pow(3));
                    }
                }
            }
        }
    }
}
