//! Check finite comparison constraints by visiting the two possible marks at each object.
use std::collections::{BTreeMap, VecDeque};

/// Return one marking, or None if the prescribed pairs conflict.
/// Every triple gives two signed endpoint coordinates and a required difference.
pub fn marking(edges: &[(i64, i64, bool)]) -> Option<BTreeMap<i64, bool>> {
    let mut adj = BTreeMap::<i64, Vec<_>>::new();
    for &(x, y, b) in edges {
        adj.entry(x).or_default().push((y, b));
        adj.entry(y).or_default().push((x, b));
    }
    let mut q = BTreeMap::new();
    for &z in adj.keys() {
        if q.contains_key(&z) {
            continue;
        }
        q.insert(z, false);
        let mut todo = VecDeque::from([z]);
        while let Some(x) = todo.pop_front() {
            for &(y, b) in &adj[&x] {
                let t = q[&x] ^ b;
                if let Some(&got) = q.get(&y) {
                    if got != t {
                        return None;
                    }
                } else {
                    q.insert(y, t);
                    todo.push_back(y);
                }
            }
        }
    }
    Some(q)
}

#[cfg(test)]
mod tests {
    use super::marking;
    #[test]
    fn fourth_comparison() {
        let mut cycle = [
            (4, -4, true),
            (-4, 6, false),
            (6, -2, false),
            (-2, 4, false),
        ];
        assert!(marking(&cycle).is_none());
        for i in 0..4 {
            let mut path = cycle.to_vec();
            path.remove(i);
            let marks = marking(&path).unwrap();
            for (x, y, b) in path {
                assert_eq!(marks[&x] ^ marks[&y], b);
            }
        }
        cycle[2].2 = true;
        assert!(marking(&cycle).is_some());
    }
    #[test]
    fn boundary() {
        assert!(marking(&[]).unwrap().is_empty());
        assert!(marking(&[(1, 1, true)]).is_none());
        assert!(marking(&[(1, 1, false)]).is_some());
        assert!(marking(&[(1, 3, false), (3, 1, true)]).is_none());
        assert_eq!(marking(&[(0, 2, true), (4, 6, false)]).unwrap().len(), 4);
    }
}
