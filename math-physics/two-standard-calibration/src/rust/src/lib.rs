//! Walk real comparison edges in the quadratic ring, then sort the visited times.
use std::cmp::Ordering;

/// An exact time a + b√2. Construction is private so the eleven-grid bound applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Time(i64, i64);

impl Ord for Time {
    fn cmp(&self, rhs: &Self) -> Ordering {
        let Self(a, b) = *self - *rhs;
        match (a.cmp(&0), b.cmp(&0)) {
            (Ordering::Greater, Ordering::Less) => (a * a).cmp(&(2 * b * b)),
            (Ordering::Less, Ordering::Greater) => (2 * b * b).cmp(&(a * a)),
            (Ordering::Equal, other) => other,
            (other, _) => other,
        }
    }
}
impl PartialOrd for Time {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}
impl std::ops::Sub for Time {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(self.0 - rhs.0, self.1 - rhs.1)
    }
}

/// Return p, q, actual cost, budget cap and both coefficients of the maximum gap.
/// The supported indices are zero through ten. No floating-point calculation is used.
pub fn grid(index: usize) -> Option<[i64; 6]> {
    if index > 10 {
        return None;
    }
    let (mut p, mut q) = (1_i64, 1_i64);
    for _ in 0..index {
        (p, q) = (p + 2 * q, p + q);
    }
    let unit = Time(1, 0);
    let mut x = Time(0, 0);
    let mut nodes = vec![x, unit];
    let mut count = 1;
    for _ in 1..q {
        x.1 += 1;
        count += 1;
        assert!(x <= Time(1, 1));
        while x >= unit {
            x = x - unit;
            count += 1;
            assert!(x >= Time(0, 0) && x <= Time(0, 1));
        }
        nodes.push(x);
    }
    nodes.sort_unstable();
    let mut peak = Time(0, 0);
    for pair in nodes.windows(2) {
        let gap = pair[1] - pair[0];
        assert!(gap > Time(0, 0));
        peak = peak.max(gap);
    }
    assert!(Time(2 * q * peak.0, 2 * q * peak.1) <= Time(3, 0));
    assert!(count <= 3 * q - 2);
    Some([p, q, count, 3 * q - 2, peak.0, peak.1])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ordered_times() {
        assert!(Time(-4, 3) < Time(-1, 1));
        assert!(Time(-4, 3) > Time(3, -2));
        assert!(Time(3, -2) > Time(0, 0));
        assert_eq!(Time(1, 1).cmp(&Time(1, 1)), Ordering::Equal);
    }
    #[test]
    fn hand_and_boundaries() {
        assert_eq!(grid(0), Some([1, 1, 1, 1, 1, 0]));
        assert_eq!(grid(2), Some([7, 5, 10, 13, -4, 3]));
        assert_eq!(grid(10).unwrap()[..4], [8119, 5741, 13858, 17221]);
        assert_eq!(grid(11), None);
        assert_eq!(grid(usize::MAX), None);
    }
}
