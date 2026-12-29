//! Integral prefix bounds with a separate witness per extremum.
use std::collections::BTreeSet;

/// Prefix counts, including the zero margins.
pub type Grid = Vec<Vec<u16>>;

/// Reachability by used columns. Reject a row immediately on the first failed interval.
pub fn survivors(lo: &Grid, hi: &Grid) -> Vec<usize> {
    let n = lo.len() - 1;
    assert!(n <= 63 && hi.len() == n + 1);
    assert!(lo.iter().chain(hi).all(|r| r.len() == n + 1));
    let mut sets = BTreeSet::from([0u64]);
    let mut counts = vec![];
    for i in 1..=n {
        let mut next = BTreeSet::new();
        for used in sets {
            for c in 0..n {
                let bit = 1u64 << c;
                if used & bit != 0 {
                    continue;
                }
                let candidate = used | bit;
                if (1..=n).all(|j| {
                    let x = (candidate & ((1u64 << j) - 1)).count_ones() as u16;
                    lo[i][j] <= x && x <= hi[i][j]
                }) {
                    next.insert(candidate);
                }
            }
        }
        counts.push(next.len());
        sets = next;
    }
    counts
}

#[test]
fn free_and_blocked() {
    let mut a = vec![vec![0, 0, 0], vec![0, 0, 1], vec![0, 1, 2]];
    let b = vec![vec![0, 0, 0], vec![0, 1, 1], vec![0, 1, 2]];
    assert_eq!(survivors(&a, &b), [2, 1]);
    a[1][1] = 1;
    assert_eq!(survivors(&a, &b), [1, 1]);
    a[1][1] = 2;
    assert_eq!(survivors(&a, &b), [0, 0]);
}
