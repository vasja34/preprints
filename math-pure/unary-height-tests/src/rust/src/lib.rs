//! Direct enumeration for the finite counting examples.
//! A fixed plane fits in a 64-bit mask. Bit `m*y+x` represents the point `(x,y)`.
//! No floating point or external crates are used.

use std::collections::BTreeSet;

/// A generated subgroup of a small square of a cyclic group.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Plane {
    modulus: u32,
    mask: u64,
}

/// Four sizes in a row test on a plane.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Counts {
    /// Size of the image of the source under the row.
    pub image: u32,
    /// Size of the zero fibre in the source.
    pub kernel: u32,
    /// Size after adding the target subgroup.
    pub join: u32,
    /// Number of source points that land in the target subgroup.
    pub cut: u32,
}

impl Plane {
    /// Enumerate all linear combinations of two generators.
    /// Coordinates are canonical residues. Moduli outside 2 through 8 do not fit the model.
    pub fn span(m: u32, u: [u32; 2], v: [u32; 2]) -> Result<Self, &'static str> {
        if !(2..=8).contains(&m) {
            return Err("use a modulus from 2 to 8");
        }
        if u.into_iter().chain(v).any(|x| x >= m) {
            return Err("generator coordinates must lie in 0..m");
        }
        let mut mask = 0;
        for i in 0..m {
            for j in 0..m {
                let x = (i * u[0] + j * v[0]) % m;
                let y = (i * u[1] + j * v[1]) % m;
                mask |= 1_u64 << (m * y + x);
            }
        }
        Ok(Self { modulus: m, mask })
    }

    /// Construct all two-generator spans, once each, in mask order.
    pub fn spans(m: u32) -> Result<BTreeSet<Self>, &'static str> {
        if !(2..=8).contains(&m) {
            return Err("use a modulus from 2 to 8");
        }
        let mut groups = BTreeSet::new();
        for u in 0..m * m {
            for v in 0..m * m {
                groups.insert(Self::span(m, [u % m, u / m], [v % m, v / m])?);
            }
        }
        Ok(groups)
    }

    /// Mask of the source. A 1 in the low bit denotes the origin.
    pub fn mask(self) -> u64 {
        self.mask
    }

    /// Count the row outputs, with target the multiples of `d` modulo `m`.
    pub fn census(self, [a, b]: [u32; 2], d: u32) -> Result<Counts, &'static str> {
        let m = self.modulus;
        if a >= m || b >= m {
            return Err("row coordinates must lie in 0..m");
        }
        if d == 0 || !m.is_multiple_of(d) {
            return Err("the target step must be a positive divisor of m");
        }
        let mut image = 0_u64;
        let mut sum = 0_u64;
        let (mut kernel, mut cut) = (0, 0);
        for i in 0..m * m {
            if self.mask & (1_u64 << i) == 0 {
                continue;
            }
            let w = (a * (i % m) + b * (i / m)) % m;
            image |= 1_u64 << w;
            kernel += u32::from(w == 0);
            cut += u32::from(w.is_multiple_of(d));
            for y in (0..m).step_by(d as usize) {
                sum |= 1_u64 << ((w + y) % m);
            }
        }
        let values = Counts {
            image: image.count_ones(),
            kernel,
            join: sum.count_ones(),
            cut,
        };
        assert_eq!(values.image * kernel, self.mask.count_ones());
        assert_eq!(values.join * cut, self.mask.count_ones() * (m / d));
        Ok(values)
    }
}

/// Exercise the two axes, every target and the full 64-point plane.
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_axes() {
        let x = Plane::span(2, [1, 0], [0, 0]).unwrap();
        let y = Plane::span(2, [0, 1], [0, 0]).unwrap();
        assert_eq!((x.mask(), y.mask()), (3, 5));
        let a = Counts {
            image: 2,
            kernel: 1,
            join: 2,
            cut: 1,
        };
        let b = Counts {
            image: 1,
            kernel: 2,
            join: 1,
            cut: 2,
        };
        assert_eq!(x.census([1, 0], 2), Ok(a));
        assert_eq!(y.census([1, 0], 2), Ok(b));
        assert_eq!(x.census([0, 1], 2), Ok(b));
        assert_eq!(y.census([0, 1], 2), Ok(a));
        assert_eq!(
            y.census([1, 0], 1),
            Ok(Counts {
                join: 2,
                cut: 2,
                ..b
            })
        );
    }

    #[test]
    fn endpoints_and_rejections() {
        let x = Plane::span(8, [1, 0], [0, 1]).unwrap();
        assert_eq!(x.mask(), u64::MAX);
        assert_eq!(x.census([0, 0], 8).unwrap().cut, 64);
        assert_eq!(Plane::spans(2).unwrap().len(), 5);
        assert!(Plane::span(0, [0, 0], [0, 0]).is_err());
        assert!(Plane::span(2, [0, 2], [0, 0]).is_err());
        assert!(Plane::spans(9).is_err());
        for (r, d) in [([0, 0], 0), ([1, 1], 3), ([8, 1], 1), ([1, 0], 16)] {
            assert!(x.census(r, d).is_err());
        }
    }
}
