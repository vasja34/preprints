//! Checked arithmetic for the finite observation tables.
//! All arguments and results are integers. No floating point or external crates.

/// Inputs outside a formula's domain are distinct from arithmetic overflow.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Overflow,
    InvalidInput,
    OffGrid,
}

type Result<T> = std::result::Result<T, Error>;

fn add(x: i128, y: i128) -> Result<i128> {
    x.checked_add(y).ok_or(Error::Overflow)
}
fn mul(x: i128, y: i128) -> Result<i128> {
    x.checked_mul(y).ok_or(Error::Overflow)
}
fn sq(x: i128) -> Result<i128> {
    mul(x, x)
}

/// Squared length with arbitrary integral steps along x₁, x₂, y₁ and y₂.
/// The leading block is the identity and the off-diagonal shear is one.
///
/// ```
/// use symplectic_walks::energy;
/// assert_eq!(energy(-1, 2, [1, 1, 1, 1]), Ok(19));
/// ```
pub fn energy(s: i128, u: i128, steps: [i128; 4]) -> Result<i128> {
    let [p, q, a, b] = steps;
    let horiz = add(add(p, mul(a, s)?)?, b)?;
    let vert = add(add(q, mul(b, u)?)?, a)?;
    add(add(sq(horiz)?, sq(vert)?)?, add(sq(a)?, sq(b)?)?)
}

/// Six initial replies, two choices of final walk and the partner dot product.
/// The last entry follows by polarization of y₁ and y₂.
pub fn transcript(s: i128, u: i128) -> Result<[i128; 9]> {
    let get = |x| energy(s, u, x);
    let a = get([0, 0, 1, 0])?;
    let b = get([0, 0, 0, 1])?;
    let both = get([0, 0, 1, 1])?;
    let twice = both
        .checked_sub(a)
        .and_then(|z| z.checked_sub(b))
        .ok_or(Error::Overflow)?;
    Ok([
        get([1, 0, 0, 0])?,
        get([0, 1, 0, 0])?,
        get([1, 1, 0, 0])?,
        a,
        b,
        get([1, 0, 0, 1])?,
        get([1, 1, 1, 1])?,
        get([1, 1, 1, 2])?,
        twice / 2,
    ])
}

/// Signed numerator of the allowance for scores m/d and n/d.
/// A strictly positive result is necessary and sufficient when the leading
/// block is the identity and the first score has magnitude below one.
pub fn remaining(m: i128, n: i128, d: i128) -> Result<i128> {
    if d <= 0 {
        return Err(Error::InvalidInput);
    }
    let used = add(sq(m)?, sq(n)?)?;
    sq(d)?.checked_sub(used).ok_or(Error::Overflow)
}

/// Twice the two shears at distance one from the centre, plus the common energy.
/// A horizontal request uses centre zero. Otherwise the centre must be a
/// half-integer for this display.
pub fn ties(p: i128, t: i128) -> Result<[i128; 3]> {
    let (center, answer) = if t == 0 {
        (0, sq(p)?)
    } else {
        let a = mul(-2, p)?;
        if a.checked_rem(t).ok_or(Error::Overflow)? != 0 {
            return Err(Error::OffGrid);
        }
        (a.checked_div(t).ok_or(Error::Overflow)?, mul(2, sq(t)?)?)
    };
    Ok([add(center, -2)?, add(center, 2)?, answer])
}

/// Adaptive budgets followed by the proved fixed interval for positive g.
pub fn budgets(g: i128) -> Result<[i128; 6]> {
    if g <= 0 {
        return Err(Error::InvalidInput);
    }
    let angles = sq(g)?;
    let d = add(g, angles)?;
    let low = add(d, 1)?;
    Ok([
        low,
        d,
        angles,
        d,
        low,
        if g <= 4 { low } else { add(d, g)? },
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn four_signs_and_a_lost_separation() {
        let order = [(1, 2), (1, -2), (-1, 2), (-1, -2)];
        let rows = order.map(|(s, u)| transcript(s, u).unwrap());
        assert!(rows.iter().all(|v| v[..6] == [1, 1, 2, 3, 6, 9]));
        assert_eq!(rows.map(|v| v[6]), [27, 11, 19, 3]);
        let other = order.map(|(s, u)| transcript(s, u / 2).unwrap());
        assert_eq!(other.map(|v| v[6]), [20, 12, 12, 4]);
        assert_eq!(other.map(|v| v[7]), [37, 21, 25, 9]);
    }

    #[test]
    fn all_shears_on_a_larger_grid() {
        for s in -9..=9 {
            for u in -9..=9 {
                let v = transcript(s, u).unwrap();
                assert_eq!(v[8], s + u);
                assert_eq!(v[6], s * s + u * u + 4 * (s + u) + 10);
            }
        }
    }

    #[test]
    fn interior_rim_exterior() {
        assert_eq!(remaining(3, 3, 5), Ok(7));
        assert_eq!(remaining(3, 4, 5), Ok(0));
        assert_eq!(remaining(4, -4, 5), Ok(-7));
        assert_eq!(remaining(0, 0, 0), Err(Error::InvalidInput));
    }

    #[test]
    fn constant_negative_and_fractional_directions() {
        assert_eq!(ties(-2, 0), Ok([-2, 2, 4]));
        assert_eq!(ties(1, -2), Ok([-1, 3, 8]));
        assert_eq!(ties(1, 3), Err(Error::OffGrid));
    }

    #[test]
    fn fixed_boundaries() {
        assert_eq!(budgets(0), Err(Error::InvalidInput));
        assert_eq!(budgets(4), Ok([21, 20, 16, 20, 21, 21]));
        assert_eq!(budgets(5), Ok([31, 30, 25, 30, 31, 35]));
    }

    #[test]
    fn overflow_is_reported() {
        assert_eq!(energy(i128::MAX, 0, [1, 0, 1, 0]), Err(Error::Overflow));
        assert_eq!(remaining(i128::MIN, 0, 1), Err(Error::Overflow));
        assert_eq!(ties(1, i128::MIN), Err(Error::OffGrid));
        assert_eq!(ties(i128::MIN, -1), Err(Error::Overflow));
        assert_eq!(budgets(i128::MAX), Err(Error::Overflow));
    }
}
