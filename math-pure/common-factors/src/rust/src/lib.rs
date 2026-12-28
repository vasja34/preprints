//! Enumerate ordered intervals and integrate the extremal reversal on each unit cell.
//! Multiplying the squared distance integral by three clears its denominator.
pub type Certificate = [i64; 8];

pub fn reversal(width: i64) -> Option<i64> {
    if !(1..=16).contains(&width) {
        return None;
    }
    // Local distance on unit cell i is 2t + (2i + 1 - width), -1/2 < t < 1/2.
    Some((0..width).map(|i| 3 * (2 * i + 1 - width).pow(2) + 1).sum())
}

fn extend(lines: &mut Vec<i64>, rows: &mut Vec<Certificate>) {
    let end = *lines.last().expect("nonempty grid");
    if end < 16 {
        for next in end + 1..=16 {
            lines.push(next);
            extend(lines, rows);
            lines.pop();
        }
        return;
    }
    let j = lines[0];
    let mut bits = 0;
    let mut longest = 0;
    let mut charge = 0;
    let mut graph_columns = 2;
    let mut exact_columns = 3;
    for pair in lines.windows(2) {
        bits += 1 << (pair[0] - 1);
        let width = pair[1] - pair[0];
        longest = longest.max(width);
        charge += reversal(width).expect("positive upper width");
        let graph = 3 + 3 + 2 + 2 + 4;
        graph_columns += graph;
        exact_columns += graph + 1 + 5;
    }
    let gain = reversal(16).unwrap() - reversal(j).unwrap() - charge - charge;
    rows.push([
        bits,
        j,
        lines.len() as i64 - 1,
        longest,
        charge,
        gain,
        graph_columns,
        exact_columns,
    ]);
}

/// Enumerate by endpoints, independently of the reference bit-mask enumeration.
pub fn all_grids() -> Vec<Certificate> {
    let mut rows = Vec::new();
    for first in 1..16 {
        extend(&mut vec![first], &mut rows);
    }
    rows.sort_unstable_by_key(|row| row[0]);
    rows
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integrated_variance() {
        assert_eq!(reversal(0), None);
        assert_eq!(reversal(17), None);
        assert_eq!(reversal(-1), None);
        assert_eq!(reversal(4), Some(64));
        assert_eq!(reversal(8), Some(512));
    }

    #[test]
    fn all_cuts_once() {
        let rows = all_grids();
        assert_eq!(rows.len(), 32767);
        for (index, row) in rows.iter().enumerate() {
            assert_eq!(row[0], index as i64 + 1);
        }
        assert_eq!(rows[2175], [2176, 8, 2, 4, 128, 3328, 30, 43]);
        assert_eq!(rows[127][5], 2560);
        assert_eq!(rows[32766][4], 15);
    }
}
