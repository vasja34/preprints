//! Integral coordinates in the glued lattice and successive saturation.
//! All matrices in this module are stored as columns.
type Column = Vec<i128>;
type Columns = Vec<Column>;

fn unit(n: usize, j: usize) -> Column {
    let mut v = vec![0; n];
    v[j] = 1;
    v
}

fn add_multiple(cols: &mut [Column], dst: usize, src: usize, q: i128) {
    let v = cols[src].clone();
    for (a, b) in cols[dst].iter_mut().zip(v) {
        *a += q * b;
    }
}

// Record inverse ambient row operations on the right of the matrix of basis vectors.
// Divisibility of consecutive pivots is immaterial for index and saturation.
fn saturate(mut cols: Columns, n: usize) -> (i128, Columns) {
    let mut inverse: Columns = (0..n).map(|j| unit(n, j)).collect();
    let mut index = 1;
    let mut r = 0;
    while r < n && r < cols.len() {
        let Some((i, j)) =
            (r..cols.len()).find_map(|j| (r..n).find(|&i| cols[j][i] != 0).map(|i| (i, j)))
        else {
            break;
        };
        cols.swap(r, j);
        for v in &mut cols {
            v.swap(r, i);
        }
        inverse.swap(r, i);
        // Every nonzero remainder reduces the absolute pivot.
        'pivot: loop {
            for i in r + 1..n {
                if cols[r][i] == 0 {
                    continue;
                }
                let q = cols[r][i] / cols[r][r];
                for v in &mut cols {
                    v[i] -= q * v[r];
                }
                add_multiple(&mut inverse, r, i, q);
                if cols[r][i] != 0 {
                    for v in &mut cols {
                        v.swap(r, i);
                    }
                    inverse.swap(r, i);
                    continue 'pivot;
                }
            }
            for j in r + 1..cols.len() {
                if cols[j][r] == 0 {
                    continue;
                }
                let q = cols[j][r] / cols[r][r];
                add_multiple(&mut cols, j, r, -q);
                if cols[j][r] != 0 {
                    cols.swap(j, r);
                    continue 'pivot;
                }
            }
            break;
        }
        index *= cols[r][r].abs();
        r += 1;
    }
    inverse.truncate(r);
    (index, inverse)
}

#[derive(Debug, PartialEq)]
pub struct Step {
    pub index: i128,
    pub gain: usize,
}

/// In a coupled block use coordinates relative to (1,1) and (0,d).
/// The horizontal generator then has coordinates (d,-1).
pub fn jumps(
    p: usize,
    q: usize,
    factors: &[i128],
    rows: &str,
    columns: &[Column],
) -> Result<Vec<Step>, &'static str> {
    let n = p.checked_add(q).ok_or("dimensions or factors")?;
    let width = p.min(q);
    if p == 0
        || q == 0
        || n > 12
        || factors.len() != width
        || factors.iter().any(|&a| !(1..=1_000_000).contains(&a))
        || factors.windows(2).any(|v| v[0] % v[1] != 0)
    {
        return Err("dimensions or factors");
    }
    let m = rows.len();
    if m == 0 || m > 6 || columns.len() > 12 {
        return Err("array size");
    }
    let dim = n * m;
    let mut basis = Vec::new();
    for (j, row) in rows.chars().enumerate() {
        if !"0UWV".contains(row) {
            return Err("unknown row");
        }
        if row == 'V' {
            basis.extend((0..n).map(|i| unit(dim, n * j + i)));
        } else if row == 'W' {
            basis.extend((p..n).map(|i| unit(dim, n * j + i)));
        } else if row == 'U' {
            for i in 0..p {
                let mut v = unit(dim, n * j + i);
                if let Some(&d) = factors.get(i) {
                    v[n * j + i] = d;
                    v[n * j + p + i] = -1;
                }
                basis.push(v);
            }
        }
    }
    let mut out = Vec::new();
    for c in columns {
        if c.len() != m || c.iter().any(|&x| !(-1024..=1024).contains(&x)) {
            return Err("coefficient");
        }
        let old = basis.len();
        for i in 0..n {
            let mut v = vec![0; dim];
            for (j, &a) in c.iter().enumerate() {
                v[j * n + i] = a;
            }
            basis.push(v);
        }
        let (index, next) = saturate(basis, dim);
        out.push(Step {
            index,
            gain: next.len() - old,
        });
        basis = next;
    }
    if basis.len() != dim {
        return Err("incomplete list");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn indices(d: &[i128], rows: &str, cols: &[Column]) -> Vec<i128> {
        jumps(d.len(), d.len(), d, rows, cols)
            .unwrap()
            .into_iter()
            .map(|s| s.index)
            .collect()
    }
    #[test]
    fn signed_measurement_and_changed_last_column() {
        for (d, u, v) in [([4, 1], 2, 162), ([2, 2], 4, 81)] {
            assert_eq!(indices(&d, "UW0", &[vec![1, 1, 2], vec![2, -1, 1]]), [u, v]);
            assert_eq!(
                indices(&d, "UW0", &[vec![1, 1, 2], vec![0, 0, 1]]),
                [u, 4 / u]
            );
        }
    }
    #[test]
    fn order_and_resaturation() {
        assert_eq!(indices(&[17], "UW", &[vec![1, 1], vec![1, 0]]), [17, 1]);
        assert_eq!(indices(&[17], "UW", &[vec![1, 0], vec![1, 1]]), [1, 1]);
        assert_eq!(indices(&[17], "0", &[vec![2], vec![3]]), [4, 1]);
        assert_eq!(indices(&[17], "0", &[vec![1]]), [1]);
        assert_eq!(indices(&[17], "V", &[]), []);
    }
    #[test]
    fn catch_bad_inputs() {
        assert_eq!(
            jumps(usize::MAX, 1, &[1], "V", &[]),
            Err("dimensions or factors")
        );
        assert_eq!(
            jumps(1, 1, &[4], "UW", &[vec![1, 0]]),
            Err("incomplete list")
        );
        assert!(jumps(1, 1, &[0], "UW", &[]).is_err());
        assert!(jumps(2, 2, &[3, 2], "UW", &[]).is_err());
        assert!(jumps(1, 1, &[1], "V", &[vec![0, 0]]).is_err());
    }
}
