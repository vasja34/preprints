//! Use divisibility counts and two scalar constraints, independently of modular enumeration.
pub fn visible(m: u64, p: u64, k: u32) -> (u32, u32) {
    assert!(p >= 2 && m > 0);
    let mut v = m;
    let mut j = 0;
    while j < k && v.is_multiple_of(p) {
        j += 1;
        v /= p;
    }
    (j, k - j)
}

pub fn heights(m: i64, h: i64, odd: bool) -> [i64; 3] {
    if odd { [h, -m, h] } else { [h, -h, m] }
}

pub fn gap(a: (i64, i64, bool), b: (i64, i64, bool), n: i64, i: usize) -> i64 {
    let dot = |u: (i64, i64, bool), v: (i64, i64, bool)| {
        if i == 2 {
            2 + heights(u.0, u.1, u.2)[2] * v.0 * v.0
        } else {
            1
        }
    };
    (1 + n * n) * dot(a, a) * dot(b, b) - dot(a, b) * dot(b, a)
}

pub fn clocks(layer: u32) -> (u32, u32) {
    let mut out = (0, 0);
    for (time, mass) in [(1, 3), (4, 2), (16, 1)] {
        if layer <= time {
            out.0 += mass;
        }
        if layer <= 2 * time {
            out.1 += mass;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn floor_order() {
        assert_eq!(visible(36, 2, 3), (2, 1));
        assert_eq!(visible(36, 3, 2), (2, 0));
        assert_eq!(visible(72, 2, 3), (3, 0));
    }
    #[test]
    fn cross_test() {
        let a = (2, 16, false);
        assert_eq!(gap(a, a, 0, 2), 0);
        assert!(gap(a, (5, 625, true), 1, 2) > 0);
    }
    #[test]
    fn masks() {
        assert_eq!(heights(6, 216, true), [216, -6, 216]);
        assert_eq!(clocks(2), (3, 6));
        assert_eq!(clocks(33), (0, 0));
    }
}
