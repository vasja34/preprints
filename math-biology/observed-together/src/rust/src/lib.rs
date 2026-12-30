//! Independent control. Rows of the observation matrix are 64-bit sets of addresses.
//! Gaussian elimination works in the field of order 65537. A separate finite
//! enumeration sorts three marks per start and never uses the matrix.
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;

const PRIME: u64 = 65_537;
const PANELS: [usize; 8] = [0, 1, 2, 4, 3, 6, 5, 7];

fn power(mut x: u64, mut k: u64) -> u64 {
    let mut y = 1;
    while k > 0 {
        if k & 1 == 1 {
            y = y * x % PRIME;
        }
        x = x * x % PRIME;
        k >>= 1;
    }
    y
}

fn words(raw: &[u8]) -> Option<[[u8; 3]; 64]> {
    if raw.len() != 64 || !raw.iter().all(|&x| x == b'*' || x.is_ascii_uppercase()) {
        return None;
    }
    let mut out = [[0; 3]; 64];
    for (i, w) in out.iter_mut().enumerate() {
        let (a, b, c) = (i >> 4, (i >> 2) & 3, i & 3);
        *w = [
            raw[i],
            raw[(b << 4) | (c << 2) | a],
            raw[(c << 4) | (a << 2) | b],
        ];
    }
    Some(out)
}

fn dimension(h: &[[u8; 3]; 64], mask: usize) -> usize {
    let mut bins = BTreeMap::new();
    for (i, w) in h.iter().enumerate() {
        for j in 0..3 {
            *bins.entry((j, w[j], 0)).or_insert(0_u64) |= 1_u64 << i;
            if mask & (1 << j) != 0 {
                *bins.entry((3 + j, w[j], w[(j + 1) % 3])).or_insert(0_u64) |= 1_u64 << i;
            }
        }
    }
    let mut pivots = [[0_u64; 64]; 64];
    let mut rank = 0;
    for bits in bins.values() {
        let mut row: [u64; 64] = std::array::from_fn(|k| (bits >> k) & 1);
        for i in 0..64 {
            let c = row[i];
            if c == 0 {
                continue;
            }
            if pivots[i][i] == 0 {
                let inv = power(c, PRIME - 2);
                for k in i..64 {
                    pivots[i][k] = row[k] * inv % PRIME;
                }
                rank += 1;
                break;
            }
            for (d, &v) in row[i..].iter_mut().zip(&pivots[i][i..]) {
                *d = (*d + PRIME - c * v % PRIME) % PRIME;
            }
        }
    }
    rank
}

fn images(h: &[[u8; 3]; 64]) -> usize {
    let mut records = HashSet::with_capacity(45_760);
    for (i, a) in h.iter().enumerate() {
        for (j, b) in h.iter().enumerate().skip(i) {
            for c in &h[j..] {
                let mut key = [0_u8; 9];
                for k in 0..3 {
                    let mut marks = [a[k], b[k], c[k]];
                    marks.sort_unstable();
                    key[3 * k..3 * k + 3].copy_from_slice(&marks);
                }
                records.insert(key);
            }
        }
    }
    records.len()
}

/// Compute the comparison table, rejecting missing or malformed rows.
pub fn census(input: &str) -> Result<String, &'static str> {
    let mut lines = input.lines();
    if lines.next() != Some("transl_table\tAAs") {
        return Err("header");
    }
    let mut rows = HashSet::new();
    let mut out = String::from("id,none,p0,p1,p2,p01,p12,p20,all,mass3\n");
    for line in lines {
        let (name, text) = line.split_once('\t').ok_or("fields")?;
        let id = name.parse::<u8>().map_err(|_| "identifier")?;
        if !rows.insert(id) {
            return Err("duplicate");
        }
        let h = words(text.as_bytes()).ok_or("table")?;
        write!(out, "{id}").unwrap();
        for mask in PANELS {
            write!(out, ",{}", dimension(&h, mask)).unwrap();
        }
        writeln!(out, ",{}", images(&h)).unwrap();
    }
    if rows.len() != 27 {
        return Err("row count");
    }
    Ok(out)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_reference_comparison() {
        let got = census(include_str!("../../python/tables.tsv")).unwrap();
        assert_eq!(got, include_str!("../../python/counts.csv"));
    }
    #[test]
    fn bad_tables() {
        assert_eq!(census("transl_table\tAAs\n1\tTT"), Err("table"));
        assert_eq!(census("transl_table\tAAs\n"), Err("row count"));
        assert!(words(&[b'?'; 64]).is_none());
    }
    #[test]
    fn control_on_one_reply() {
        let h = words(&[b'L'; 64]).unwrap();
        for k in PANELS {
            assert_eq!(dimension(&h, k), 1);
        }
        assert_eq!(images(&h), 1);
    }
}
