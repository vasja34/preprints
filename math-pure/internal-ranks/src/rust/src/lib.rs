//! Recover the new card from two conditional lookup tables.
//! The implementation never decodes the spare symbol into coordinates.

pub const CASES: [(usize, usize); 8] = [
    (2, 1),
    (2, 2),
    (2, 3),
    (2, 4),
    (2, 5),
    (3, 1),
    (3, 2),
    (4, 1),
];

fn alphabet(b: usize, m: usize) -> usize {
    assert!(CASES.contains(&(b, m)));
    b.pow(m as u32)
}

pub fn table(b: usize, m: usize) -> Vec<usize> {
    let q = alphabet(b, m);
    let left = q.pow(b as u32);
    let h = left / q / b;
    let mut map = vec![usize::MAX; left * b * h];
    let weights: Vec<_> = (0..b).map(|i| q.pow((b - i - 1) as u32)).collect();
    for j in 0..b {
        let mut seen = vec![usize::MAX; left];
        let mut out = vec![0; left];
        let mut spare = vec![0; left];
        let mut digit = vec![0; left];
        let mut letter = vec![0; left];
        for x in 0..left {
            let letters: Vec<_> = weights.iter().map(|w| x / w % q).collect();
            let y = letters[j];
            let residue = |i: usize| (letters[i] + b - letters[0] % b) % b;
            let upper = letters
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != j)
                .fold(0, |c, (_, a)| c * (q / b) + a / b);
            let group = (2..b).fold(upper, |c, i| b * c + residue(i));
            let image = (y / b * b + residue(1)) * h + group;
            let key = image * b + y % b;
            assert_eq!(seen[key], usize::MAX);
            seen[key] = x;
            out[x] = image;
            spare[x] = group;
            digit[x] = residue(1);
            letter[x] = y;
        }
        for x in 0..left {
            for r in 0..h {
                // Its crossed report has to be the old Y, and its free
                // residue has to be the residue of the old group.
                let new = seen[(letter[x] * h + r) * b + digit[x]];
                assert_eq!(letter[new] * h + spare[x], out[x]);
                map[(x * b + j) * h + r] = (new * b + j) * h + spare[x];
            }
        }
    }
    map
}

/// Construct the valid binary masks row by row.
pub fn questions() -> (Vec<u32>, Vec<u32>) {
    let mut x = Vec::new();
    let rows: Vec<u32> = (0u32..16).filter(|v| v.count_ones() == 2).collect();
    for &a in &rows {
        for &b in &rows {
            for &c in &rows {
                for &d in &rows {
                    let val = a + (b << 4) + (c << 8) + (d << 12);
                    if (0..4).all(|i| ((val >> i) & 0x1111).count_ones() == 2) {
                        x.push(val);
                    }
                }
            }
        }
    }
    let mut y = vec![255, 65280];
    for seed in 0..256 {
        let mask = (0..8).map(|i| 1 << (2 * i + ((seed >> i) & 1))).sum();
        y.push(mask);
    }
    x.sort_unstable();
    y.sort_unstable();
    (x, y)
}

/// Transform a prefix walk into the largest absolute suffix.
pub fn price(a: [i32; 4]) -> (i32, i32) {
    let (mut lo, mut hi, mut total, mut turns) = (0, 0, 0, 0);
    for v in a {
        total += v;
        turns += v.abs();
        lo = lo.min(total);
        hi = hi.max(total);
    }
    ((hi - total).max(total - lo), turns)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn involutions() {
        for (b, m) in CASES {
            let v = table(b, m);
            for (i, j) in v.iter().enumerate() {
                assert_eq!(v[*j], i);
            }
        }
    }
    #[test]
    fn mask_complements() {
        let (x, y) = questions();
        assert_eq!((x.len(), y.len()), (90, 258));
        for c in [x, y] {
            for j in &c {
                assert!(c.contains(&(65535 - j)));
            }
        }
    }
    #[test]
    fn tails() {
        assert_eq!(price([2, -2, 2, -2]), (2, 8));
        assert_eq!(price([-1, -2, 0, -2]), (5, 5));
    }
    #[test]
    #[should_panic]
    fn excluded() {
        table(4, 2);
    }
}
