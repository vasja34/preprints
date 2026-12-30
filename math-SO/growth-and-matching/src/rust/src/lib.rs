//! Exact finite counts for the alphabet with one object at each integer cost.
//! The recurrence sums over all splittings of the residual budget.

/// Count ordered words with nonnegative integer entries and sum at most a limit.
/// Returns None if the caller requests more than 64 slots or a limit over 500,
/// or if the checked arithmetic exceeds the machine integer range.
pub fn words(slots: usize, limit: usize) -> Option<u128> {
    if slots > 64 || limit > 500 {
        return None;
    }
    let mut counts = vec![1_u128; limit + 1];
    for _ in 0..slots {
        for i in 1..=limit {
            counts[i] = counts[i].checked_add(counts[i - 1])?;
        }
    }
    Some(counts[limit])
}

#[cfg(test)]
mod tests {
    use super::words;
    #[test]
    fn same_budget() {
        assert_eq!(words(2, 2), Some(6));
        assert_eq!(words(1, 2), Some(3));
        assert_eq!(words(3, 6), Some(84));
        assert_eq!(words(4, 0), Some(1));
        assert_eq!(words(0, 6), Some(1));
    }
    #[test]
    fn refuse_excess() {
        assert_eq!(words(65, 0), None);
        assert_eq!(words(64, 500), None);
        assert_eq!(words(1, 501), None);
    }
}
