//! Two integer-only censuses with different traversal orders.
//!
//! The square test stops at the first repeated nonzero squared slope.
//! The point test fixes (a,x,y), infers b and keeps every signed slope.
//! Bounds are for primes in 5..500. Both controls reject any other domain.

mod quintic;
pub use quintic::quintic;

fn prime(p: usize) -> bool {
    (5..500).contains(&p)
        && (2..)
            .take_while(|d| d * d <= p)
            .all(|d| !p.is_multiple_of(d))
}

/// Primes from five through 499, in numerical order.
pub fn primes() -> impl Iterator<Item = usize> {
    (5..500).filter(|&p| prime(p))
}

fn smooth(p: usize, a: usize, b: usize) -> bool {
    !(4 * a * a * a + 27 * b * b).is_multiple_of(p)
}

/// Search for an ordinary pair in every smooth short equation.
/// The last two entries are −1 when there is no failed model.
pub fn first_hit(p: usize) -> (usize, usize, isize, isize) {
    assert!(prime(p));
    let mut inverse = vec![0; p];
    let mut square = vec![false; p];
    let mut cube = vec![0; p];
    let mut seen = vec![usize::MAX; p];
    let mut offset = vec![0; p];
    for i in 1..p {
        square[i * i % p] = true;
        cube[i] = i * i % p * i % p;
        inverse[i] = (1..p)
            .find(|j| 4 * i * j % p == 1)
            .expect("Nonzero field denominator");
    }
    let (mut total, mut failed, mut first_a, mut first_b) = (0, 0, -1, -1);
    for a in 0..p {
        for (x, slot) in offset.iter_mut().enumerate() {
            *slot = (cube[x] + a * x) % p;
        }
        for b in 0..p {
            if !smooth(p, a, b) {
                continue;
            }
            total += 1;
            let mut hit = false;
            for (x, value) in offset.iter().enumerate() {
                let mut f = value + b;
                if f >= p {
                    f -= p;
                }
                if !square[f] {
                    continue;
                }
                let d = (3 * x * x + a) % p;
                let k = d * d % p * inverse[f] % p;
                if k == 0 || 3 * x % p == k {
                    continue;
                }
                if seen[k] == total {
                    hit = true;
                    break;
                }
                seen[k] = total;
            }
            if !hit {
                if failed == 0 {
                    first_a = a as isize;
                    first_b = b as isize;
                }
                failed += 1;
            }
        }
    }
    assert_eq!(total, p * (p - 1));
    if p >= 41 {
        assert_eq!(failed, 0);
    }
    if p == 37 {
        let mut directions = vec![None; p];
        for (x, c) in cube.iter().enumerate() {
            for y in 0..p {
                if y * y % p != (c + 9) % p {
                    continue;
                }
                assert_ne!(y, 0);
                for (m, slot) in directions.iter_mut().enumerate() {
                    if 3 * x * x % p == 2 * m * y % p {
                        assert!(slot.is_none() || *slot == Some(x));
                        *slot = Some(x);
                    }
                }
            }
        }
        assert_eq!(directions.iter().flatten().count(), 25);
    }
    (total, failed, first_a, first_b)
}

/// Signed nonzero slopes from all contacts, including flexes.
/// Rows give the minimum, its multiplicity, total number of useful
/// directions over all smooth models, and the number with no such direction.
pub fn signed(p: usize) -> (usize, usize, u64, usize) {
    assert!(prime(p));
    let mut minimum = p;
    let mut attained = 0;
    let mut mass = 0_u64;
    let mut failures = 0;
    let mut total = 0;
    // One ordinate from each opposite pair. Both signs contribute to
    // the count, with separate slots. Neither m=0 nor y=0 is included.
    let ordinates: Vec<_> = (1..=(p - 1) / 2)
        .map(|y| {
            let inverse = (1..p).find(|v| 2 * v * y % p == 1).expect("Field inverse");
            (y * y % p, inverse)
        })
        .collect();
    let mut hits = vec![0_u8; p * p];
    let mut n = vec![0; p];
    for a in 0..p {
        hits.fill(0);
        n.fill(0);
        for x in 0..p {
            let d = (3 * x * x + a) % p;
            if d == 0 {
                continue;
            }
            let bias = p - (x * x * x + a * x) % p;
            for &(yy, inv) in &ordinates {
                let mut b = yy + bias;
                if b >= p {
                    b -= p;
                }
                let m = d * inv % p;
                for slope in [m, p - m] {
                    let slot = &mut hits[b * p + slope];
                    *slot += 1;
                    if *slot == 2 {
                        n[b] += 1;
                    }
                }
            }
        }
        for (b, &value) in n.iter().enumerate() {
            if !smooth(p, a, b) {
                continue;
            }
            total += 1;
            assert_eq!(value % 2, 0);
            if value == 0 {
                failures += 1;
            }
            if value < minimum {
                minimum = value;
                attained = 0;
            }
            if value == minimum {
                attained += 1;
            }
            if p >= 41 {
                assert!(43 * value >= 2 * p);
            }
            mass += value as u64;
        }
    }
    assert_eq!(total, p * (p - 1));
    (minimum, attained, mass, failures)
}

/// Compare full line counts for one representative of every primitive
/// direction up to unit scaling at depth two over 37.
pub fn directions() -> usize {
    const P: usize = 37;
    const Q: usize = P * P;
    let mut roots = vec![Vec::new(); Q];
    for y in 0..Q {
        roots[y * y % Q].push(y);
    }
    let points = |a, b| {
        let mut curve = Vec::new();
        for x in 0..Q {
            for &y in &roots[(x * x % Q * x + a * x + b) % Q] {
                curve.push((x, y));
            }
        }
        curve
    };
    let original = points(0_usize, 9_usize);
    let mut total = 0;
    for (u, v) in (0..Q)
        .map(|m| ((Q - m) % Q, 1))
        .chain((0..P).map(|j| (1, P * j)))
    {
        let mut anchor = None;
        for &(x, y) in &original {
            if ((v % P) * (3 * (x % P) * (x % P)) + 2 * u * (y % P)).is_multiple_of(P) {
                assert!(anchor.is_none() || anchor == Some(x % P));
                anchor = Some(x % P);
            }
        }
        let changed = points(P, (9 + Q - P * anchor.unwrap_or(0)) % Q);
        let mut difference = [0_i32; Q];
        for &(x, y) in &original {
            difference[(u * x + v * y) % Q] += 1;
        }
        for &(x, y) in &changed {
            difference[(u * x + v * y) % Q] -= 1;
        }
        assert!(difference.iter().all(|&z| z == 0));
        total += 1;
    }
    assert_eq!(total, 1406);
    total
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_interval() {
        assert_eq!(primes().count(), 93);
        assert_eq!(primes().filter(|p| *p >= 41).count(), 83);
        assert_eq!(first_hit(5), (20, 14, 0, 1));
        assert_eq!(first_hit(37), (1332, 6, 0, 9));
        assert_eq!(first_hit(41), (1640, 0, -1, -1));
    }
    #[test]
    fn opposite_slopes_and_flexes() {
        for p in primes().take_while(|p| *p <= 47) {
            assert_eq!(signed(p).3, first_hit(p).1);
        }
        assert_eq!(signed(43).0, 2);
        assert_eq!(signed(43).1, 21);
    }
    #[test]
    fn complete_primitive_classes() {
        assert_eq!(directions(), 37 * 38);
    }
    #[test]
    #[should_panic]
    fn reject_composite() {
        first_hit(49);
    }
    #[test]
    #[should_panic]
    fn reject_out_of_domain() {
        signed(503);
    }
}
