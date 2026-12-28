//! Independent integer controls using placements, signed orbits and convex combinations.

pub const N: i64 = 252;
pub const FIELDS: [usize; 5] = [0, 2, 3, 5, 7];

/// Generate the deck from its blank row and its repeated pattern.
pub fn deck() -> [usize; 512] {
    let mut count = [0; 512];
    count[0] = 4;
    for blank in 0..3 {
        for bits in [1, 2, 4, 7] {
            let w = (0..3)
                .filter(|&i| i != blank)
                .map(|i| bits << (3 * i))
                .sum::<usize>();
            count[w] += 1;
        }
    }
    count
}

/// The two tensor coordinates of a basis element are encoded in its address.
/// Return the destination and the sign bit for the given operator.
fn action(cell: usize, v: usize) -> (usize, usize) {
    let a = v >> 1;
    let b = v & 1;
    match cell {
        0 => (v, a),
        1 => (v, b),
        2 => (v, 1 ^ a ^ b),
        3 => (v ^ 1, 0),
        4 => (v ^ 2, 0),
        5 => (v ^ 3, 1),
        6 => (v ^ 1, a),
        7 => (v ^ 2, b),
        8 => (v ^ 3, a ^ b),
        _ => panic!("invalid cell"),
    }
}

/// A consistent signed orbit gives one degree of freedom. In characteristic
/// two a negative sign has the same action as a positive sign.
pub fn signs(p: usize, i: usize, w: usize) -> usize {
    assert!(FIELDS.contains(&p) && i < 6 && w < 8);
    let mut seen = [None; 4];
    let mut rank = 0;
    for start in 0..4 {
        if seen[start].is_some() {
            continue;
        }
        let mut stack = vec![(start, 0)];
        let mut consistent = true;
        while let Some((v, bit)) = stack.pop() {
            if let Some(prev) = seen[v] {
                if bit != prev && p != 2 {
                    consistent = false;
                }
                continue;
            }
            seen[v] = Some(bit);
            for k in 0..3 {
                let cell = if i < 3 { 3 * i + k } else { 3 * k + i - 3 };
                let (u, b) = action(cell, v);
                stack.push((u, bit ^ b ^ ((w >> k) & 1)));
            }
        }
        rank += usize::from(consistent);
    }
    rank
}

/// Determinant by expansion with integer entries.
fn det(m: &[[i64; 4]], columns: &[usize]) -> i64 {
    if columns.is_empty() {
        return 1;
    }
    columns
        .iter()
        .enumerate()
        .map(|(j, &c)| {
            let mut rest = columns.to_vec();
            rest.remove(j);
            let s = if j % 2 == 0 { 1 } else { -1 };
            s * m[0][c] * det(&m[1..], &rest)
        })
        .sum()
}

fn four_rows(m: &[[i64; 4]], p: usize) -> bool {
    for i in 0..m.len() {
        for j in 0..i {
            for k in 0..j {
                for l in 0..k {
                    let v = det(&[m[l], m[k], m[j], m[i]], &[0, 1, 2, 3]);
                    if (p == 0 && v != 0) || (p != 0 && v % (p as i64) != 0) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Check rank on both parts for the origin. The four blank directions are free.
fn origin(p: usize, i: usize, j: usize) -> (usize, usize) {
    let mut active = vec![];
    let mut other = vec![];
    for (k, (a, b)) in [
        ([1, 0, 0, 0], [0, 1, 0, 0]),
        ([0, 0, 1, 0], [0, 0, 0, 1]),
        ([1, 0, 1, 0], [0, 1, 0, 1]),
        ([0, -1, 1, 0], [1, 1, 0, 1]),
    ]
    .into_iter()
    .enumerate()
    {
        let sum = std::array::from_fn(|t| a[t] + b[t]);
        for (r, row) in [a, b, sum].into_iter().enumerate() {
            if (k == 0 || k == j + 1) && r != i {
                active.push(row)
            } else {
                other.push(row)
            }
        }
    }
    assert!(four_rows(&active, p) && four_rows(&other, p));
    (0, 4)
}

/// Price the private axes and count the rank of the shared two-symbol code.
/// Every pair of distinct entries sees a full pair in that code.
pub fn half(tag: char, p: usize, i: usize, j: usize) -> (usize, usize) {
    assert!(i < 3 && j < 3 && FIELDS.contains(&p));
    if tag == 'O' {
        return origin(p, i, j);
    }
    let mut on = [false; 3];
    let mut off = [false; 3];
    let mut private = 0;
    for r in 0..3 {
        if r != i {
            private += 7;
        }
        for c in 0..3 {
            if c == j && r != i {
                on[r] = true;
                private += 3;
            } else {
                off[r] = true;
            }
        }
    }
    let dimension = |bits: [bool; 3]| 4 * bits.into_iter().filter(|x| *x).count().min(2);
    let image_on = private + dimension(on);
    let image_off = 48 - private + dimension(off);
    match tag {
        'P' => (56 - image_off, 56 - image_on),
        'Q' => (28 - image_on, 84 - image_off),
        _ => panic!("unknown vertex"),
    }
}

/// Count selected positions using a row-deletion operation on the mask.
pub fn coordinate(w: u32, i: usize, j: usize) -> (usize, usize) {
    assert!(w < 512 && w.count_ones() == 5 && i < 3 && j < 3);
    let left = ((w >> (j * 3)) & 7) & !(1 << i);
    let d = 2 + left.count_ones() as usize;
    (d, 8 - d)
}

type Point = (i64, i64);
fn cross(a: Point, b: Point) -> i64 {
    a.0 * b.1 - a.1 * b.0
}
fn in_hull(edges: &[Point], x: Point) -> bool {
    edges.windows(2).any(|pair| {
        let d = cross(pair[0], pair[1]);
        let a = cross(pair[0], x);
        let b = cross(x, pair[1]);
        d > 0 && a >= 0 && b >= 0 && a + b <= d
    })
}

/// Triangles from the origin to consecutive boundary vertices.
pub fn region(r: i64, s: i64) -> usize {
    assert!(r >= 0 && s >= 0 && r + s <= N);
    let test = |k| in_hull(&[(k, 0), (196, 56), (56, 196), (0, k)], (r, s));
    if test(180) { 2 } else { usize::from(test(196)) }
}

/// The scheduled tail in integer units of 1/(36 N²). Integrate each stretch
/// of the piecewise constant lamp probability up to the selected level.
pub fn scheduled(w: i64, t: i64) -> i64 {
    assert!((196..=N).contains(&w) && (0..=N).contains(&t));
    let a = 9 * w - 4 * N;
    let b = 9 * w - 5 * N;
    if 2 * a * t <= 3 * N * N {
        18 * w * t
    } else if b * t >= (b - N) * N {
        9 * N * N - 18 * (N - w) * (N - t)
    } else {
        3 * N * N + 8 * N * t
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn counts() {
        let c = deck();
        assert_eq!(c.iter().sum::<usize>(), 16);
        assert_eq!(c.iter().filter(|x| **x != 0).count(), 13);
        for p in FIELDS {
            for i in 0..6 {
                let s = (0..8).map(|w| signs(p, i, w)).sum::<usize>();
                if p == 2 {
                    assert!(s >= 8);
                } else {
                    assert_eq!(s, 4);
                }
            }
        }
    }
    #[test]
    fn transition() {
        assert_eq!(region(189, 0), 1);
        assert_eq!(region(189, 32), 2);
        for w in 196..=252 {
            assert_eq!(scheduled(w, 0), 0);
            assert_eq!(scheduled(w, 126), 7 * N * N);
            assert_eq!(scheduled(w, 252), 9 * N * N);
        }
    }
    #[test]
    fn reflected() {
        for p in FIELDS {
            for i in 0..3 {
                for j in 0..3 {
                    assert_eq!(half('O', p, i, j), (0, 4));
                    assert_eq!(half('P', p, i, j), (20, 28));
                    assert_eq!(half('Q', p, i, j), (0, 48));
                }
            }
        }
    }
}
