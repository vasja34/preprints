//! Three levels. Index a tree by its six unnormalised counts.
use std::collections::BTreeMap;

/// Cells in the order 11, 12, 13, 22, 23, 33.
pub type Counts = [u16; 6];

/// List rooted components directly. A root has one spare slot, a nonroot two.
pub fn components() -> [Counts; 8] {
    [
        [1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 1, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 1],
        [0, 0, 1, 0, 0, 1],
        [0, 0, 0, 0, 1, 1],
        [0, 1, 0, 0, 1, 1],
        [0, 2, 0, 0, 1, 1],
    ]
}

/// Minimise the number of nodes in four-node components by adjoining one
/// component at a time. This construction does not use the closed formula.
pub fn forest(limit: u16) -> BTreeMap<Counts, u16> {
    assert!(limit <= 64);
    let mut levels = vec![BTreeMap::new(); usize::from(limit) + 1];
    levels[0].insert([0; 6], 0);
    for size in 0..usize::from(limit) {
        let (past, next) = levels.split_at_mut(size + 1);
        for (x, cost) in &past[size] {
            for t in components() {
                let k = t.iter().sum::<u16>();
                if let Some(target) = next.get_mut(usize::from(k - 1)) {
                    let y = std::array::from_fn(|i| x[i] + t[i]);
                    let p = cost + if k == 4 { 4 } else { 0 };
                    let old = target.entry(y).or_insert(p);
                    *old = p.min(*old);
                }
            }
        }
    }
    levels.into_iter().skip(1).flatten().collect()
}

#[test]
fn move_and_failure() {
    let all = forest(10);
    assert_eq!(all.get(&[0, 2, 0, 0, 1, 2]), Some(&4));
    assert_eq!(all.get(&[0, 1, 1, 0, 1, 2]), Some(&0));
    assert_eq!(all.get(&[0, 0, 2, 0, 1, 2]), None);
    assert_eq!(all.get(&[0, 4, 0, 1, 2, 3]), Some(&4));
    assert!(forest(0).is_empty());
}
