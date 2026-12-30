//! Direct integer coefficient enumeration and exact-total transfer.
//! No row-multiplicity formula or floating-point cutoff is used.
#[derive(Debug, PartialEq)]
pub struct Board {
    pub disk: i64,
    pub square: i64,
    pub greatest: i64,
    pub costs: Vec<u128>,
}

pub fn board(t: i64, u: i64, r: i64, collect: bool) -> Option<Board> {
    if !(0..=1).contains(&t)
        || !(1..=4_000_000).contains(&u)
        || !(1..=2048).contains(&r)
        || (collect && r > 107)
    {
        return None;
    }
    let bound = r * r;
    let mut result = Board {
        disk: 0,
        square: 0,
        greatest: 0,
        costs: if collect {
            vec![0; bound as usize + 1]
        } else {
            vec![]
        },
    };
    let price = |x: i64, y: i64| x * x + t * x * y + u * y * y;
    for y in -2 * r..=2 * r {
        if 4 * price(0, y) - (price(1, y) - price(0, y) - 1).pow(2) > 4 * bound {
            continue;
        }
        for x in -2 * r..=2 * r {
            let n = price(x, y);
            let l = price(x + 1, y) - n - 1;
            if l * l <= 4 * bound && 4 * n - l * l <= 4 * bound {
                result.square += 1;
                result.greatest = result.greatest.max(n);
            }
            if n <= bound {
                result.disk += 1;
                if collect {
                    result.costs[n as usize] += 1;
                }
            }
        }
    }
    Some(result)
}

/// The entries of the state record exact expenditure.
pub fn lists(counts: &[u128], k: usize) -> Option<u128> {
    if counts.first() != Some(&1) || counts.len() > 1025 || k > 512 {
        return None;
    }
    let mut state = vec![0u128; counts.len()];
    state[0] = 1;
    for _ in 0..k {
        let mut next = vec![0u128; counts.len()];
        for (paid, &ways) in state.iter().enumerate() {
            if ways == 0 {
                continue;
            }
            for (extra, &n) in counts[..counts.len() - paid].iter().enumerate() {
                let v = &mut next[paid + extra];
                *v = v.checked_add(n.checked_mul(ways)?)?;
            }
        }
        state = next;
    }
    state.into_iter().try_fold(0u128, u128::checked_add)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn endpoint() {
        for r in 1..=12 {
            let lo = board(0, r * r, r, true).unwrap();
            let hi = board(0, r * r + 1, r, true).unwrap();
            assert_eq!(lo.square, 3 * hi.square);
            for k in 1..=5 {
                assert_eq!(
                    lists(&lo.costs, k).unwrap() - lists(&hi.costs, k).unwrap(),
                    2 * k as u128
                );
            }
        }
    }
    #[test]
    fn menus() {
        for (u, pair, triple) in [(2, 53, 159), (3, 33, 75), (4, 17, 0), (5, 13, 0)] {
            let b = board(0, u, 2, true).unwrap();
            assert_eq!(lists(&b.costs, 2), Some(pair));
            if triple > 0 {
                assert_eq!(lists(&b.costs, 3), Some(triple));
            }
        }
        assert_eq!(lists(&board(1, 1, 1, true).unwrap().costs, 2), Some(13));
    }
    #[test]
    fn reject() {
        assert_eq!(lists(&[1, u128::MAX], 2), None);
        assert_eq!(lists(&[0, 1], 1), None);
        assert!(board(1, 0, 1, true).is_none());
        assert!(board(2, 1, 1, true).is_none());
        assert!(board(0, 1, 108, true).is_none());
    }
}
