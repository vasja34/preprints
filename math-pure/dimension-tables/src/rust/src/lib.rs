//! Independent controls for the matched profiles and the tetrahedron.
//!
//! Native calculations use explicit field rows, sets of vectors and a
//! twelve-tick clock. No inputs or intermediate tables come from Python.

use std::collections::HashSet;

type Vector = [u8; 12];
const EDGE: [u8; 4] = [0b000111, 0b011001, 0b101010, 0b110100];

/// Multiplication mod x^4 + x + 1.
fn mul(mut x: u8, mut y: u8) -> u8 {
    let mut z = 0;
    while y > 0 {
        if y & 1 != 0 {
            z ^= x;
        }
        y >>= 1;
        x <<= 1;
        if x & 16 != 0 {
            x ^= 19;
        }
    }
    z
}

fn row(t: u8, d: usize) -> Vector {
    let mut r = [0; 12];
    let mut x = 1;
    for v in r.iter_mut().take(d) {
        *v = x;
        x = mul(t, x);
    }
    r
}

fn rank(rows: impl Iterator<Item = Vector>, d: usize) -> usize {
    let mut basis = [[0; 12]; 12];
    let mut size = 0;
    for mut r in rows {
        for i in 0..d {
            let pivot = r[i];
            if pivot == 0 {
                continue;
            }
            if basis[i][i] == 0 {
                let inv = (1..16).find(|x| mul(pivot, *x) == 1).unwrap();
                for (dst, x) in basis[i].iter_mut().zip(r.iter()).take(d) {
                    *dst = mul(*x, inv);
                }
                size += 1;
                break;
            }
            for (dst, x) in r.iter_mut().zip(basis[i].iter()).take(d) {
                *dst ^= mul(*x, pivot);
            }
        }
    }
    size
}

fn kernel(r: Vector, d: usize) -> impl Iterator<Item = Vector> {
    assert_eq!(r[0], 1);
    (1..d).map(move |j| {
        let mut v = [0; 12];
        v[j] = 1;
        v[0] = r[j];
        v
    })
}

fn field_tables(n: usize) -> Vec<Vec<(usize, usize)>> {
    let mut field = vec![vec![(0, 0); n]; 1 << n];
    for (s, tab) in field.iter_mut().enumerate().skip(1) {
        for (j, entry) in tab.iter_mut().enumerate().skip(3) {
            let rows = (0..n)
                .filter(|i| s & (1 << i) != 0)
                .map(|i| row(i as u8, j));
            let lines = rank(rows.clone(), j);
            let planes = rank(rows.flat_map(|r| kernel(r, j)), j);
            *entry = (lines, planes);
        }
    }
    field
}

fn masks(n: usize, h: usize) -> Vec<usize> {
    (0..1usize << n)
        .filter(|s| s.count_ones() as usize == h)
        .collect()
}

/// Count the multiplicities by subsets, independently of a binomial library.
fn offers(n: usize, h: usize, j: usize) -> (usize, usize) {
    let x = masks(n - j - 1, h - 2).len();
    let y = masks(n - j - 1, n - h - 2).len();
    (x, y)
}

fn profiles(out: &mut Vec<String>, n: usize) {
    let field = field_tables(n);
    for h in 2..n - 1 {
        let words = masks(n, h);
        let d = words.iter().filter(|w| **w & 1 != 0).count();
        let mut summary = vec![None; n + 1];
        let mut sizes = vec![0; n + 1];
        let mut cost = 0;
        let mut types = vec![];
        for j in 3..n {
            let (x, y) = offers(n, h, j);
            types.push((j, x, y));
            cost += (27720 / j) * (x + (j - 1) * (j - 1) * y);
        }
        for (s, tab) in field.iter().enumerate().skip(1) {
            let k = s.count_ones() as usize;
            let span = words.iter().filter(|w| **w & s != 0).count();
            let common = words.iter().filter(|w| **w & s == s).count();
            let mut b = (0, 0);
            for &(j, x, y) in &types {
                let (l, p) = tab[j];
                b.0 += l * x + p * y;
                // Orthogonal duality exchanges the meet with the sum.
                b.1 += (j - p) * x + (j - l) * y;
            }
            assert_eq!((span, common), b, "subset {s}, n={n}, h={h}");
            assert_eq!(*summary[k].get_or_insert(b), b);
            sizes[k] += 1;
        }
        for k in 1..=n {
            let (span, common) = summary[k].unwrap();
            let count = sizes[k];
            out.push(format!(
                "B,{n},{h},{k},{count},{},{d},{span},{common},{cost}",
                words.len()
            ));
        }
    }
}

fn edge_union(s: usize) -> u8 {
    let mut result = 0;
    for (i, e) in EDGE.iter().enumerate() {
        if s & (1 << i) != 0 {
            result |= *e;
        }
    }
    result
}

/// Work with the actual six edges. Each residual is in half-symbol units.
/// The twelve midpoint samples are exact on the induced step functions.
fn prefix(index: usize) -> String {
    let residual: [usize; 4] = std::array::from_fn(|i| index / 7_usize.pow((3 - i) as u32) % 7);
    let mut need = 0;
    for s in 1..16 {
        let mut total = 0;
        for (i, r) in residual.iter().enumerate() {
            if s & (1 << i) != 0 {
                total += r;
            }
        }
        need = need.max((2 * edge_union(s).count_ones() as usize).saturating_sub(total));
    }
    let mut order = [0, 1, 2, 3];
    order.sort_by_key(|i| (residual[*i], *i));
    let mut cost = 0;
    let mut got = [0; 4];
    for tick in 0..12 {
        let mut known = 0;
        for i in order {
            let extra = (EDGE[i] & !known).count_ones() as usize;
            if extra > 0 && 12 * residual[i] <= (2 * tick + 1) * extra {
                known |= EDGE[i];
            }
        }
        cost += known.count_ones() as usize;
        for (i, e) in EDGE.iter().enumerate() {
            got[i] += (known & e).count_ones();
        }
    }
    assert!(cost <= 6 * need);
    format!(
        "P,{index},{need},{cost},{},{},{},{}",
        got[0], got[1], got[2], got[3]
    )
}

/// Adjoin a binary vector to a subspace represented by its 64 membership bits.
fn adjoin(u: u64, v: u32) -> u64 {
    let mut out = u;
    let mut left = u;
    while left != 0 {
        let x = left.trailing_zeros();
        out |= 1u64 << (x ^ v);
        left &= left - 1;
    }
    out
}
fn small_spaces() -> Vec<u64> {
    let mut list = vec![1u64];
    let mut seen = HashSet::from([1u64]);
    let mut i = 0;
    while i < list.len() {
        let u = list[i];
        let mut remaining = !u;
        while remaining != 0 {
            let v = remaining.trailing_zeros();
            let larger = adjoin(u, v);
            remaining &= !larger;
            if seen.insert(larger) {
                list.push(larger);
            }
        }
        i += 1;
    }
    list
}

fn maxima(out: &mut Vec<String>) {
    let spaces = small_spaces();
    assert_eq!(spaces.len(), 2825);
    let a = EDGE.map(|e| {
        (0..6)
            .filter(|i| e & (1 << i) != 0)
            .fold(1u64, |s, i| adjoin(s, 1 << i))
    });
    let b = [1u32, 2, 4, 7].map(|normal| {
        let mut space = adjoin(1, normal);
        for plane in 1u32..8 {
            if (plane & normal).count_ones().is_multiple_of(2) {
                space = adjoin(space, plane << 3);
            }
        }
        space
    });
    for (tag, arr) in [("A", a), ("B", b)] {
        let mut best = [0; 7];
        for u in &spaces {
            let d = u.count_ones().ilog2() as usize;
            let reward: u32 = arr.iter().map(|v| (u & v).count_ones().ilog2()).sum();
            best[d] = best[d].max(reward);
        }
        let values = best.map(|x| x.to_string()).join(",");
        out.push(format!("S,{tag},{},{values}", spaces.len()));
    }
}

/// Emit a deterministic record for every test instance.
pub fn records() -> Vec<String> {
    let mut out: Vec<String> = (0..2401).map(prefix).collect();
    for n in 4..=12 {
        profiles(&mut out, n);
    }
    maxima(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn field_is_invertible() {
        for x in 1..16 {
            assert_eq!((0..16).map(|y| mul(x, y)).collect::<HashSet<_>>().len(), 16);
        }
        assert_eq!(rank((0..12).map(|i| row(i, 9)), 9), 9);
        assert_eq!(rank(kernel(row(7, 8), 8), 8), 7);
    }
    #[test]
    fn edge_gains() {
        assert_eq!(prefix(800), "P,800,6,36,24,20,14,14");
        assert_eq!(prefix(0), "P,0,12,72,36,36,36,36");
        assert_eq!(prefix(2400), "P,2400,0,0,0,0,0,0");
    }
    #[test]
    fn exact_envelopes() {
        let mut data = vec![];
        maxima(&mut data);
        assert_eq!(
            data,
            ["S,A,2825,0,2,4,6,8,10,12", "S,B,2825,0,2,5,8,9,10,12"]
        );
    }
    #[test]
    fn field_and_subsets() {
        let mut data = vec![];
        profiles(&mut data, 4);
        assert_eq!(data[1], "B,4,2,2,6,6,3,5,1,46200");
    }
}
