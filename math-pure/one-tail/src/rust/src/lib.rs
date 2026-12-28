//! Midpoint enumeration, elimination and minimization of the new quadratic load.

/// The active part of an integer matrix over F_p. The pivots of this sparse
/// matrix are 1 or 7, so p=11 gives the rational ranks for every submatrix.
fn active_rank(mask: usize, p: i32) -> usize {
    let mut m = [[1, 0, 1], [0, 1, 1], [0, 0, 7]];
    let mut rank = 0;
    for col in 0..3 {
        if mask & (4 >> col) == 0 {
            continue;
        }
        if let Some(pivot) = (rank..3).find(|&j| m[j][col] % p != 0) {
            m.swap(rank, pivot);
            let row = m[rank];
            for b in m.iter_mut().skip(rank + 1) {
                let f = b[col];
                for (x, y) in b.iter_mut().zip(row) {
                    *x = (*x * row[col] - f * y).rem_euclid(p);
                }
            }
            rank += 1;
        }
    }
    rank
}

/// Return eight sign cells followed by two binary operations, a repeated
/// test, and the ranks over Q and F_7. Each angular unit represents two cases.
pub fn angular(degree: usize) -> Option<[usize; 13]> {
    if degree >= 45 {
        return None;
    }
    let mut counts = [0; 13];
    for j in 0..360 {
        let a = (j + 450 - degree) % 360 < 180;
        let b = j < 180;
        for c in [false, true] {
            let i = 4 * usize::from(a) + 2 * usize::from(b) + usize::from(c);
            counts[i] += 1;
            counts[8] += usize::from(a && b);
            counts[9] += usize::from(a || b);
            counts[10] += usize::from({
                let first = a || b;
                let second = b || c;
                first && second
            });
            counts[11] += active_rank(i, 11);
            counts[12] += active_rank(i, 7);
        }
    }
    Some(counts)
}

pub type Counts = [usize; 4];
/// Generate all weak compositions with each part bounded by two.
pub fn rows() -> Vec<Counts> {
    let mut out = Vec::new();
    for x in 0..=2 {
        for y in 0..=2 {
            for z in 0..=2 {
                if (2..=4).contains(&(x + y + z)) {
                    out.push([x, y, z, 4 - x - y - z]);
                }
            }
        }
    }
    out
}

/// Compare the squared norms after the candidate insertion. The last
/// two outputs count deficits on the lighter side, separately by class.
pub fn quadratic(a: Counts, b: Counts) -> Option<(String, [usize; 6])> {
    for r in [a, b] {
        if r.iter().any(|&x| x > 2) || r.iter().sum::<usize>() != 4 {
            return None;
        }
    }
    let mut labels = String::new();
    let mut load = [0usize; 4];
    for (x, y) in a.into_iter().zip(b) {
        let (bin, after) = [0, 2]
            .into_iter()
            .map(|j| {
                let mut t = load;
                t[j] += x;
                t[j + 1] += y;
                (j, t)
            })
            .min_by_key(|(_, t)| t.iter().map(|x| x * x).sum::<usize>())?;
        labels.push(if bin == 0 { 'L' } else { 'R' });
        load = after;
    }
    let [la, lb, ra, rb] = load;
    Some((labels, [la, lb, ra, rb, 2 - la.min(ra), 2 - lb.min(rb)]))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn calibration() {
        assert_eq!(angular(0).unwrap()[8..], [180, 540, 450, 1080, 990]);
        assert_eq!(angular(30).unwrap()[8..], [240, 480, 420, 1080, 960]);
        assert_eq!(angular(45), None);
        assert_eq!(rows().len(), 19);
        assert_eq!(
            quadratic([2, 1, 1, 0], [0, 2, 1, 1]),
            Some(("LRLL".into(), [3, 2, 1, 2, 1, 0]))
        );
        assert_eq!(quadratic([usize::MAX, 2, 1, 1], [1; 4]), None);
        assert_eq!(quadratic([0; 4], [1; 4]), None);
    }
    #[test]
    fn all_cases() {
        for d in 0..45 {
            let t = angular(d).unwrap();
            assert_eq!(t[..8].iter().sum::<usize>(), 720);
            assert_eq!(t[11] - t[12], t[7]);
        }
        for a in rows() {
            for b in rows() {
                let (_, z) = quadratic(a, b).unwrap();
                assert_eq!((z[0] + z[2], z[1] + z[3]), (4, 4));
            }
        }
    }
}
