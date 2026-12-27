//! Direct finite checks for the examples in the two-way observation paper.
//! None of the controls depends on a numerical linear algebra library.

use std::collections::BTreeSet;

/// Count actual outputs of multiplication in a finite window.
pub fn image_size(p: u32, depth: u32, factor: u32) -> usize {
    let modulus = p.pow(depth);
    (0..modulus)
        .map(|x| (x * factor) % modulus)
        .collect::<BTreeSet<_>>()
        .len()
}

/// Cumulative sector intersections in units of 1/24, M=4. The unit-rank
/// graph uses the input coordinate and one additional coordinate in A.
pub fn reports(slots: i32, top: i32) -> (i32, i32) {
    assert!((1..=3).contains(&slots) && (0..=4).contains(&top));
    let first = (slots - 1).min(1);
    let second = slots - 1 - first;
    if top <= slots {
        let portion = 6 * top / slots;
        (first * portion, second * portion)
    } else {
        let fill = 6 * (top - slots) / (4 - slots);
        // The graph follows the newly admitted part of the output.
        (
            fill + 6 * first + (1 - first) * fill,
            fill + 6 * second + (1 - second) * fill,
        )
    }
}

/// Walk the score axis from the bottom in steps of one. At each cut record
/// the missing mass. Integer scoring makes this a literal finite integral.
pub fn price24(scores: [i32; 4], slots: i32) -> i32 {
    let low = *scores.iter().min().unwrap();
    let high = *scores.iter().max().unwrap();
    (low..high)
        .map(|t| {
            let top = scores.iter().filter(|&&x| x > t).count() as i32;
            let (a, b) = reports(slots, top);
            6 * top - a - b
        })
        .sum()
}

/// Edges in circuit order and the optional diagonal.
pub const EDGES: [(usize, usize); 5] = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)];

/// Assign vertex signs along each connected component. A failed assignment
/// costs one per component regardless of how many cycles it contains.
pub fn unbalanced(negative: u32, kept: u32) -> u32 {
    let mut values = [None; 4];
    let mut count = 0;
    for start in 0..4 {
        if values[start].is_some() {
            continue;
        }
        values[start] = Some(false);
        let mut todo = vec![start];
        let mut bad = false;
        while let Some(i) = todo.pop() {
            for (e, &(a, b)) in EDGES.iter().enumerate() {
                if (kept >> e) & 1 == 0 || (i != a && i != b) {
                    continue;
                }
                let j = if a == i { b } else { a };
                let sign = values[i].unwrap() ^ ((negative >> e) & 1 == 1);
                match values[j] {
                    Some(s) => bad |= sign != s,
                    None => {
                        values[j] = Some(sign);
                        todo.push(j);
                    }
                }
            }
        }
        count += u32::from(bad);
    }
    count
}

/// For a k by k binary matrix given in row-major bits, count kernel vectors.
pub fn kernel_size(bits: u32, k: u32) -> usize {
    let side = 1 << k;
    (0..side)
        .filter(|x| {
            (0..k).all(|i| {
                let row = (bits >> (i * k)) & (side - 1);
                (row & x).count_ones().is_multiple_of(2)
            })
        })
        .count()
}

/// Count all (x,y) on which the parity of yᵀFx is one. This uses dot products
/// directly. It need not use any of the ranks returned by the other control.
pub fn separated(bits: u32, k: u32) -> u32 {
    let side = 1 << k;
    let mut result = 0;
    for x in 0..side {
        let mut image = 0u32;
        for i in 0..k {
            let row = (bits >> (i * k)) & (side - 1);
            image |= ((row & x).count_ones() & 1) << i;
        }
        for y in 0..side {
            result += (image & y).count_ones() & 1;
        }
    }
    result
}

/// Attain the six-point bound. For each pair, count ordered atoms whose
/// displacements differ. Positions 0..2 are even and 3..5 are odd.
pub fn atom_moves(x: usize, y: usize) -> usize {
    let mut result = 0;
    for i in 0..3 {
        for j in 3..6 {
            result += usize::from((x == i || x == j) != (y == i || y == j));
        }
    }
    result
}

/// Compute every sublist image of the two information designs.
pub fn words(common: bool, mask: u32) -> usize {
    let mut patterns = BTreeSet::new();
    for x in 0..4 {
        for y in 0..4 {
            for z in 0..4 {
                let last = if common { 4 * x + (y ^ z) } else { 4 * y + z };
                let answers = [4 * x + y, 4 * x + z, last];
                let mut record = [0; 3];
                for i in 0..3 {
                    if mask & (1 << i) != 0 {
                        record[i] = answers[i];
                    }
                }
                patterns.insert(record);
            }
        }
    }
    patterns.len()
}

/// On a finite plane over Z/9, one mask uses a coordinate line. If the
/// second input uses the other line, the answer changes at equal mass.
pub fn mask_image(changed: bool) -> usize {
    let mut out = BTreeSet::new();
    for i in 0..9 {
        for j in 0..9 {
            let (x, y) = if changed { (i, j) } else { (i + j, 0) };
            out.insert((3 * x % 9, 3 * y % 9));
        }
    }
    out.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_hidden_layer() {
        assert_eq!(image_size(3, 1, 3), image_size(3, 1, 9));
        assert_eq!((image_size(3, 2, 3), image_size(3, 2, 9)), (3, 1));
    }
    #[test]
    fn different_profiles_meet_in_the_middle() {
        let x = [-3, -1, 0, 4];
        let y = [-3, -1, 1, 3];
        assert_eq!(price24(x, 2), price24(y, 2));
        assert_eq!([1, 2, 3].map(|s| price24(x, s)), [32, 24, 24]);
        assert_eq!(price24(y, 1), 24);
        assert_eq!(price24([4; 4], 3), 0);
    }
    #[test]
    fn two_negative_triangles_still_give_one_component() {
        assert_eq!(unbalanced(16, 31), 1);
        assert_eq!(unbalanced(16, 15), 0);
    }
    #[test]
    fn a_common_mask_matters() {
        assert_eq!((mask_image(false), mask_image(true)), (3, 9));
    }
    #[test]
    fn same_information_record() {
        for mask in 0..8 {
            assert_eq!(words(false, mask), words(true, mask));
        }
    }
    #[test]
    fn two_rows() {
        assert_eq!(atom_moves(0, 1), 6);
        assert_eq!(atom_moves(1, 4), 4);
        assert_eq!(atom_moves(4, 5), 6);
    }
}
