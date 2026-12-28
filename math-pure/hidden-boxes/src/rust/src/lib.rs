//! Exact interval calculation in units of 1/32768.
//! Each output row is keyed by the placement and the three right endpoints.

#[derive(Clone, Copy)]
struct Interval {
    end: i64,
    length: i64,
    sign: i64,
    transfer: i64,
}

fn partition(interior: bool) -> Vec<Interval> {
    let bands: &[(i64, i64, i64)] = if interior {
        &[
            (6, 0, 0),
            (8, 1, -1),
            (9, -1, 2),
            (10, 0, 0),
            (12, 0, -1),
            (16, 0, 0),
        ]
    } else {
        &[(6, 0, 0), (8, 1, -2), (15, 0, 0), (16, -1, 2)]
    };
    let mut previous = 0;
    bands
        .iter()
        .map(|&(end, sign, transfer)| {
            let length = end - previous;
            previous = end;
            Interval {
                end,
                length,
                sign,
                transfer,
            }
        })
        .collect()
}

fn measure(a: Interval, b: Interval, c: Interval) -> (i64, i64) {
    let raw = 8 * a.length * b.length * c.length + 16 * a.sign * b.sign * c.sign;
    (raw, raw + a.transfer * b.transfer * c.transfer)
}

fn through(axis: &[Interval], end: i64) -> Interval {
    let mut all = Interval {
        end,
        length: end,
        sign: 0,
        transfer: 0,
    };
    for band in axis.iter().take_while(|p| p.end <= end) {
        all.sign += band.sign;
        all.transfer += band.transfer;
    }
    all
}

/// Compute the mass and CDF columns by evaluating the product of interval integrals.
/// Bit 2 selects an interior first axis. Bits 1 and 0 select the remaining two.
pub fn experiment(mask: u8) -> Result<Vec<[i64; 8]>, &'static str> {
    if mask > 7 {
        return Err("Expected a three-bit placement");
    }
    let [a, b, c] = [4, 2, 1].map(|bit| partition(mask & bit != 0));
    let mut output = Vec::new();
    for &x in &a {
        for &y in &b {
            for &z in &c {
                let (s, t) = measure(x, y, z);
                let (p, q) = measure(through(&a, x.end), through(&b, y.end), through(&c, z.end));
                output.push([i64::from(mask), x.end, y.end, z.end, s, t, p, q]);
            }
        }
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_negative_cell_then_a_probability() {
        for mask in 0..8 {
            let table = experiment(mask).unwrap();
            assert_eq!(table.iter().filter(|r| r[4] < 0).count(), 1);
            assert!(table.iter().any(|r| r[4] == -8 && r[5] == 0));
            for at in [4, 5] {
                assert_eq!(table.iter().map(|r| r[at]).sum::<i64>(), 32768);
            }
            assert!(table.iter().all(|r| r[5] >= 0));
        }
    }

    #[test]
    fn every_boundary_is_fixed() {
        for mask in 0..8 {
            let table = experiment(mask).unwrap();
            for row in &table {
                if row[1..4].contains(&16) {
                    assert_eq!(row[6], row[7]);
                    assert_eq!(row[7], 8 * row[1] * row[2] * row[3]);
                }
            }
            assert_eq!(
                table.iter().map(|r| (r[6] - r[7]).abs()).max(),
                Some(8 >> mask.count_ones())
            );
        }
    }

    #[test]
    fn refuse_unknown_placement() {
        assert!(experiment(8).is_err());
    }
}
