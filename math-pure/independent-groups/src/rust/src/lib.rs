//! Exhaust all indicated events using bit sets and parity characters.
const FOUR: [u32; 4] = [1, 2, 4, 7];
const SEVEN: [u32; 7] = [1, 2, 3, 4, 5, 6, 7];

fn column(d: u32) -> u8 {
    (0..8u32).fold(0u8, |v, i| v | ((((i & d).count_ones() % 2) as u8) << i))
}

fn energy(mask: u8) -> u32 {
    // The four odd characters survive subtracting the translate by 111.
    // Their complement pairs are (i, 7-i). Parseval on the 3-cube.
    (0..4)
        .filter(|i| ((mask >> i) ^ (mask >> (7 - i))) & 1 == 1)
        .count() as u32
        * 4
}

fn projections(out: &mut Vec<String>, bits: &[u8], next: usize, size: usize, pos: &mut Vec<usize>) {
    if size > 0 {
        for i in next..=bits.len() - size {
            pos.push(i);
            projections(out, bits, i + 1, size - 1, pos);
            pos.pop();
        }
    } else {
        let label: String = pos.iter().map(|n| n.to_string()).collect();
        for x in 0..1usize << pos.len() {
            let mut rows = u8::MAX;
            for (k, &i) in pos.iter().rev().enumerate() {
                rows &= if (x >> k) & 1 == 1 { bits[i] } else { !bits[i] };
            }
            let count = rows.count_ones();
            assert_eq!(count, 8u32 >> pos.len());
            out.push(format!(
                "T{} {label} {x:0w$b} {count}",
                bits.len(),
                w = pos.len()
            ));
        }
    }
}

pub fn controls() -> Vec<String> {
    let mut out = Vec::new();
    for (directions, k) in [(FOUR.as_slice(), 3), (SEVEN.as_slice(), 2)] {
        let m = directions.len();
        let bits: Vec<u8> = directions.iter().copied().map(column).collect();
        projections(&mut out, &bits, 0, k, &mut Vec::new());
        for mask in 1..=u8::MAX {
            let s = mask.count_ones();
            let counts = bits
                .iter()
                .map(|v| (v & mask).count_ones().to_string())
                .collect::<Vec<_>>()
                .join(",");
            let total = if m == 4 { energy(mask) } else { s * (8 - s) };
            out.push(format!("E{m} {mask} {s} {counts} {total}"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn four_character_pairs() {
        assert_eq!(energy(1), 4);
        assert_eq!(energy(0b1000_0001), 0);
        assert_eq!(energy(0b0000_1111), 16);
    }
    #[test]
    fn all_characters_are_balanced() {
        for d in SEVEN {
            assert_eq!(column(d).count_ones(), 4);
        }
    }
    #[test]
    fn record_count_and_first_cell() {
        let rows = controls();
        assert_eq!(rows.len(), 626);
        assert_eq!(rows[0], "T4 012 000 1");
    }
}
