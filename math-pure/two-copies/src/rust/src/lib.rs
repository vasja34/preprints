//! Independent finite orbit counts and sums of squared column lengths.

fn mul(a: u16, b: u16, d: u32) -> u16 {
    let mut h = 0;
    let mut x = a;
    // Modulo two the two polynomials become t^d + t + 1.
    for bit in 0..d {
        if b & (1 << bit) != 0 {
            h ^= x;
        }
        x <<= 1;
        if x & (1 << d) != 0 {
            x ^= (1 << d) | 3;
        }
    }
    h
}

fn inv(x: u16, d: u32) -> u16 {
    (1..1 << d)
        .find(|y| mul(x, *y, d) == 1)
        .expect("Nonzero field element")
}

fn orbit(x: u16, d: u32) -> Vec<u16> {
    let mut r = Vec::new();
    let mut t = x;
    loop {
        r.push(t);
        t = mul(t, t, d);
        if t == x {
            break;
        }
        assert!(r.len() <= d as usize);
    }
    r
}

/// Each row corresponds to one projective change of the labels.
pub fn labels(d: u32) -> Vec<Vec<u16>> {
    assert!(d == 2 || d == 7);
    let t = 2;
    let values = [
        t,
        1 ^ t,
        inv(t, d),
        mul(t, inv(t ^ 1, d), d),
        inv(t ^ 1, d),
        mul(t ^ 1, inv(t, d), d),
    ];
    let r: Vec<_> = values.into_iter().map(|x| orbit(x, d)).collect();
    assert!(r.iter().all(|v| v.len() == d as usize));
    r
}

/// Independent tensor roots and a single shared embedding.
pub fn counts(u: &[u16], v: &[u16]) -> (usize, usize) {
    assert_eq!(u.len(), v.len());
    let independent = u.iter().map(|a| v.iter().filter(|b| a == *b).count()).sum();
    let shared = u.iter().zip(v).filter(|(a, b)| a == b).count();
    (independent, shared)
}

/// Distinct outcomes on one independent draw and on one shared draw.
pub fn populations(r: &[Vec<u16>]) -> (usize, usize) {
    let mut all = r.concat();
    all.sort_unstable();
    all.dedup();
    let mut first: Vec<_> = r.iter().map(|v| v[0]).collect();
    first.sort_unstable();
    first.dedup();
    (all.len(), first.len())
}

/// Total size and sum of squares, by levels of the conjugate partition.
pub fn layers(a: [u64; 5]) -> (u64, u64) {
    let (mut mass, mut squares, mut level) = (0, 0, 0);
    for u in a.into_iter().rev() {
        level += u;
        mass += level;
        squares += level * level;
    }
    (mass, squares)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn inverses() {
        for d in [2, 7] {
            for a in 1..(1 << d) {
                assert_eq!(mul(a, inv(a, d), d), 1);
            }
        }
    }
    #[test]
    fn comparison() {
        let r = labels(7);
        assert_eq!(populations(&r), (42, 6));
        assert_eq!(counts(&r[0], &r[0]), (7, 7));
        assert_eq!(counts(&r[1], &r[0]), (0, 0));
        let q = labels(2);
        assert_eq!(populations(&q), (2, 2));
        assert_eq!(counts(&q[0], &q[1]), (2, 0));
    }
    #[test]
    fn heights() {
        assert_eq!(layers([1, 0, 1, 0, 0]), (4, 6));
        assert_eq!(layers([0, 0, 0, 0, 4]), (20, 80));
        assert_eq!(layers([0; 5]), (0, 0));
    }
    #[test]
    #[should_panic]
    fn bad_field() {
        labels(5);
    }
}
