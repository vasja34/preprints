//! Independent relation and contingency counts for three fair bits.
//! Letters use the binary order S,U,V. Relations are sampled by entire
//! orbits of unordered pairs, with the diagonal forced.

type Relation = [u8; 8];

fn orbit(i: usize, j: usize) -> Relation {
    let mut rows = [0; 8];
    for swap in [false, true] {
        for flip in 0..4 {
            let act = |a: usize| {
                (if swap {
                    (a & 4) | ((a & 1) << 1) | ((a & 2) >> 1)
                } else {
                    a
                }) ^ flip
            };
            let (a, b) = (act(i), act(j));
            rows[a] |= 1 << b;
            rows[b] |= 1 << a;
        }
    }
    rows
}

/// Encode classes in order of first appearance. Two related letters
/// must have the same row, which tests transitivity in this representation.
fn partition(rows: Relation) -> Option<String> {
    let mut classes = Vec::new();
    let mut out = String::new();
    for row in rows {
        if rows
            .iter()
            .enumerate()
            .any(|(j, &r)| row & (1 << j) != 0 && row != r)
        {
            return None;
        }
        if !classes.contains(&row) {
            classes.push(row);
        }
        let id = classes.iter().position(|&x| x == row).unwrap();
        out.push(char::from(b'0' + id as u8));
    }
    Some(out)
}

/// Return all invariant partitions, including the two endpoints.
pub fn invariant() -> Vec<String> {
    let mut orbits = Vec::new();
    for i in 0..8 {
        for j in 0..i {
            let r = orbit(i, j);
            if !orbits.contains(&r) {
                orbits.push(r);
            }
        }
    }
    let mut result = Vec::new();
    for mask in 0..1usize << orbits.len() {
        let mut rel: Relation = std::array::from_fn(|i| 1 << i);
        for (o, group) in orbits.iter().enumerate() {
            if mask & (1 << o) != 0 {
                for (dst, src) in rel.iter_mut().zip(group) {
                    *dst |= src;
                }
            }
        }
        if let Some(tag) = partition(rel) {
            result.push(tag);
        }
    }
    result.sort();
    result
}

/// Equality of the two row sums and the two column sums is equivalent
/// to both pairwise independence tests for a fair masked truth table.
pub fn balanced() -> Vec<u8> {
    (0u8..16)
        .filter(|&mask| {
            let f = |i: u8| (mask >> i) & 1;
            f(0) + f(1) == f(2) + f(3) && f(0) + f(2) == f(1) + f(3)
        })
        .collect()
}

/// Frequencies in cells (S,T) = 00, 01, 10, 11 after a second erasure.
pub fn counts(bits: u8) -> Option<[u64; 4]> {
    if !(1..=24).contains(&bits) {
        return None;
    }
    let words = 1u64 << bits;
    Some([4 * words, 0, 4, 4 * (words - 1)])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn graph_and_controls() {
        let all = invariant();
        assert_eq!(all.len(), 14);
        assert!(all.windows(2).all(|w| w[0] < w[1]));
        assert!(all.iter().any(|s| s == "01230123"));
        assert!(!all.iter().any(|s| s == "00110011"));
        assert_eq!(balanced(), [0, 6, 9, 15]);
    }
    #[test]
    fn broken_chain() {
        assert_eq!(partition([3, 7, 6, 8, 16, 32, 64, 128]), None);
        assert_eq!(counts(7), Some([512, 0, 4, 508]));
        assert_eq!(counts(6), Some([256, 0, 4, 252]));
        assert_eq!(counts(0), None);
    }
}
