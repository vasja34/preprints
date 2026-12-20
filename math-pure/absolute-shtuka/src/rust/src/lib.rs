//! Exact finite controls. Ranks below are ordinary vector-space ranks.
//! Nothing in this crate constructs an infinite measured system.

/// An element of `F₂[X]/(X²+X+1)`, encoded as a constant and a linear bit.
/// The three nonzero codes 1,2,3 are 1, θ, θ² in that order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct F4(u8);

impl F4 {
    /// Zero of the field.
    pub const ZERO: Self = Self(0);
    /// Multiplicative identity.
    pub const ONE: Self = Self(1);
    /// All elements ordered by their binary-polynomial representations.
    pub const ALL: [Self; 4] = [Self::ZERO, Self::ONE, Self(2), Self(3)];

    /// Checked decoding, without reducing out-of-range integers.
    pub fn decode(code: usize) -> Option<Self> {
        Self::ALL.get(code).copied()
    }

    /// Return the two-bit representation.
    pub fn code(self) -> u8 {
        self.0
    }

    /// Entrywise Frobenius at the prime 2.
    pub fn twist(self) -> Self {
        self * self
    }

    /// Apply the row to a generator of the line with affine slope `self`.
    pub fn evaluate(self, [a, b]: [Self; 2]) -> Self {
        a + b * self
    }

    /// The row image of that line has rank zero or one.
    pub fn row_rank(self, row: [Self; 2]) -> u8 {
        u8::from(self.evaluate(row) != Self::ZERO)
    }
}

impl std::ops::Add for F4 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        // Addition in the basis (1, θ) is the direct sum of two binary additions.
        const SUM: [[u8; 4]; 4] = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]];
        Self(SUM[usize::from(self.0)][usize::from(rhs.0)])
    }
}

impl std::ops::Mul for F4 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        // θ³ = 1. The positive codes are powers with exponents 0,1,2.
        if self == Self::ZERO || rhs == Self::ZERO {
            return Self::ZERO;
        }
        Self(1 + (self.0 + rhs.0 - 2) % 3)
    }
}

/// Test domains in F₄². The vertical axis is separate from the affine lines.
#[derive(Clone, Copy, Debug)]
pub enum Domain {
    /// Zero subspace.
    Zero,
    /// Whole plane.
    Plane,
    /// Vertical line.
    Vertical,
    /// Span of (1, s).
    Line(F4),
}

impl Domain {
    /// Decode the reference domain, where nonnegative k represents (k,1).
    /// Inversion and squaring agree on the nonzero elements of F₄.
    pub fn from_matrix_code(k: i8) -> Option<Self> {
        match k {
            -3 => Some(Self::Zero),
            -2 => Some(Self::Plane),
            -1 => Some(Self::Line(F4::ZERO)),
            0 => Some(Self::Vertical),
            1..=3 => Some(Self::Line(F4::decode(usize::try_from(k).ok()?)?.twist())),
            _ => None,
        }
    }

    /// Rank of the image of this domain under a row-major 2 by 2 matrix.
    pub fn rank(self, [a, b, c, d]: [F4; 4]) -> u8 {
        let nz = |x, y| u8::from(x != F4::ZERO || y != F4::ZERO);
        match self {
            Self::Zero => 0,
            Self::Plane => nz(a, b).max(nz(c, d)) + u8::from(a * d != b * c),
            Self::Vertical => nz(b, d),
            Self::Line(s) => nz(s.evaluate([a, b]), s.evaluate([c, d])),
        }
    }
}

/// Dimensions, component count and common period for the simultaneous
/// unit translation of two cyclic sets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Grid {
    /// Number of cells.
    pub size: usize,
    /// Number of orbits.
    pub components: usize,
    /// Cells visited in a single orbit.
    pub period: usize,
}

/// Return no result for a zero modulus or a product beyond the machine range.
pub fn diagonal_grid(d: usize, e: usize) -> Option<Grid> {
    if d == 0 || e == 0 {
        return None;
    }
    let size = d.checked_mul(e)?;
    let (mut a, mut b) = (d, e);
    while b > 0 {
        (a, b) = (b, a % b);
    }
    Some(Grid {
        size,
        components: a,
        period: size / a,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field_laws() {
        for a in F4::ALL {
            assert_eq!(a + a, F4::ZERO);
            assert_eq!(a.twist().twist(), a);
            assert_eq!(a * F4::ONE, a);
            if a != F4::ZERO {
                assert_eq!(a * a * a, F4::ONE);
            }
            for b in F4::ALL {
                assert_eq!(a + b, b + a);
                assert_eq!(a * b, b * a);
                assert_eq!((a + b).twist(), a.twist() + b.twist());
                for c in F4::ALL {
                    assert_eq!((a * b) * c, a * (b * c));
                    assert_eq!((a + b) + c, a + (b + c));
                    assert_eq!(a * (b + c), a * b + a * c);
                }
            }
        }
    }

    #[test]
    fn two_lines() {
        let [_, one, t, t2] = F4::ALL;
        assert_eq!(t * t, t2);
        assert_eq!(t.evaluate([t, one]), F4::ZERO);
        assert_eq!(t.evaluate([t2, one]), one);
        for a in F4::ALL {
            for b in F4::ALL {
                assert_eq!(one.row_rank([a, b]), one.row_rank([a.twist(), b.twist()]));
            }
        }
    }

    #[test]
    fn invalid_inputs() {
        for k in [4, 256, usize::MAX] {
            assert!(F4::decode(k).is_none());
        }
        for k in [-4, 4, i8::MIN, i8::MAX] {
            assert!(Domain::from_matrix_code(k).is_none());
        }
        for (d, e) in [(0, 1), (2, 0), (usize::MAX, 2)] {
            assert_eq!(diagonal_grid(d, e), None);
        }
    }

    #[test]
    fn two_components() {
        let g = diagonal_grid(4, 6).unwrap();
        assert_eq!(
            g,
            Grid {
                size: 24,
                components: 2,
                period: 12
            }
        );
        let orbit = |start: usize| {
            (0..g.period)
                .map(|i| (i % 4, (i + start) % 6))
                .collect::<std::collections::BTreeSet<_>>()
        };
        let (a, b) = (orbit(0), orbit(1));
        assert!(a.is_disjoint(&b));
        assert_eq!(a.len() + b.len(), g.size);
    }
}
