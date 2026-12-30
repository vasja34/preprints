//! Independent check by deleting sources and sinks in a graph of coincident paths.
//! Partial colourings retain every unassigned name as its own symbol.
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

type Row = [u8; 64];

fn observations(q: &Row, width: usize) -> BTreeMap<Vec<u8>, Vec<usize>> {
    let mut fibres = BTreeMap::<_, Vec<_>>::new();
    for word in 0..(1usize << (2 * (width + 2))) {
        let key: Vec<u8> = (0..width)
            .rev()
            .map(|i| q[(word >> (2 * i)) & 63])
            .collect();
        fibres.entry(key).or_default().push(word);
    }
    fibres
}

fn fixed(q: &Row, m: usize) -> Vec<usize> {
    let sets = observations(q, m);
    (1..=m + 2)
        .filter(|&j| {
            let mask = 3 << (2 * (m + 2 - j));
            sets.values()
                .all(|xs| xs.iter().all(|x| (x ^ xs[0]) & mask == 0))
        })
        .collect()
}

fn facts(q: &Row) -> (usize, bool, bool) {
    let pairs = observations(q, 2);
    let mut second = true;
    let mut rect = true;
    for words in pairs.values() {
        for x in words {
            for y in words {
                second &= (x ^ y) & 48 == 0;
                rect &= words.binary_search(&((x & 192) | (y & 63))).is_ok();
            }
        }
    }
    (pairs.len(), second, second && rect)
}

// Index a paired state (ab,uv) as the two columns (a,u),(b,v).
// There are sixteen diagonal states. Equal labels always preserve those paths.
fn invertible(q: &Row) -> bool {
    let mut incoming = [0u16; 256];
    let mut outgoing = [0u16; 256];
    for (i, u) in q.iter().enumerate() {
        for (j, v) in q.iter().enumerate() {
            if u == v {
                let a = 4 * (i >> 4) + (j >> 4);
                let b = (i & 12) + ((j >> 2) & 3);
                let c = 4 * (i & 3) + (j & 3);
                outgoing[16 * a + b] |= 1 << c;
                incoming[16 * b + c] |= 1 << a;
            }
        }
    }
    let mut live = [true; 256];
    let mut pending: VecDeque<_> = (0..256)
        .filter(|&v| incoming[v] == 0 || outgoing[v] == 0)
        .collect();
    while let Some(v) = pending.pop_front() {
        if !live[v] {
            continue;
        }
        live[v] = false;
        let (a, b) = (v / 16, v % 16);
        for c in 0..16 {
            if incoming[v] & (1 << c) != 0 {
                let w = 16 * c + a;
                outgoing[w] &= !(1 << b);
                if outgoing[w] == 0 {
                    pending.push_back(w);
                }
            }
            if outgoing[v] & (1 << c) != 0 {
                let w = 16 * b + c;
                incoming[w] &= !(1 << a);
                if incoming[w] == 0 {
                    pending.push_back(w);
                }
            }
        }
    }
    live.iter().filter(|&&value| value).count() == 16
}

fn descend(row: &Row, order: &[u8], output: &mut Vec<Row>) {
    if !invertible(row) {
        return;
    }
    if let Some((&next, rest)) = order.split_first() {
        for level in 0..4 {
            let child = row.map(|u| if u == next { level } else { u });
            descend(&child, rest, output);
        }
    } else {
        output.push(*row);
    }
}

fn reduced(q: &Row) -> Vec<Row> {
    let anchor = [q[0], q[21], q[42], q[63]];
    assert_eq!(anchor.into_iter().collect::<BTreeSet<_>>().len(), 4);
    assert!(!anchor.contains(&b'*'));
    let start = q.map(|x| match anchor.iter().position(|k| *k == x) {
        Some(i) => i as u8,
        None => x,
    });
    let letters: Vec<_> = b"RSVEAQLCWTYHIMNDKPGF"
        .iter()
        .copied()
        .filter(|s| start.contains(s))
        .collect();
    assert_eq!(letters.len(), 16);
    let mut output = Vec::new();
    descend(&start, &letters, &mut output);
    output
}

fn with_five(j: u8, q: &Row) -> bool {
    let groups = match j {
        12 => "FILMV APT CKNW GRS DEHQY",
        16 => "DEF PRS IKMNV ACGTW HLQY",
        22 => "FHLQ PRS IKMN ACGTW DEVY",
        23 => "FNV PRS HKLQY ACGTW DEIM",
        26 => "FILMV APT HKNQY GRS CDEW",
        32 => "FHLQY PRS IKMNV ACGT DEW",
        _ => return false,
    };
    let compressed = q.map(|u| {
        if u == b'*' {
            u
        } else {
            groups
                .split_whitespace()
                .position(|g| g.as_bytes().contains(&u))
                .unwrap() as u8
        }
    });
    invertible(&compressed)
}

fn parse(data: &str) -> Result<Vec<(u8, Row)>, &'static str> {
    let mut lines = data.lines();
    if lines.next() != Some("transl_table\tAAs") {
        return Err("header");
    }
    let mut seen = BTreeSet::new();
    let mut rows = Vec::new();
    for line in lines {
        let (name, text) = line.split_once('\t').ok_or("fields")?;
        let k = name.parse::<u8>().map_err(|_| "identifier")?;
        let q: Row = text.as_bytes().try_into().map_err(|_| "length")?;
        if !seen.insert(k)
            || !q.iter().all(|v| b"*ACDEFGHIKLMNPQRSTVWY".contains(v))
            || !b"ACDEFGHIKLMNPQRSTVWY".iter().all(|v| q.contains(v))
        {
            return Err("table");
        }
        rows.push((k, q));
    }
    if seen.len() != 27 {
        return Err("catalogue size");
    }
    Ok(rows)
}

/// Count successful groupings independently of the period-three and period-four search.
pub fn census(data: &str) -> Result<String, &'static str> {
    let mut out = String::from("id,pairs,second,rect,raw_width,cycle2,cycle3,valid4,min_groups\n");
    for (j, q) in parse(data)? {
        let (pairs, second, rect) = facts(&q);
        let width = (1..=3)
            .find(|&m| !fixed(&q, m).is_empty())
            .ok_or("raw width")?;
        let mut two = BTreeSet::new();
        let mut three = BTreeSet::new();
        for x in 0..64 {
            let y = (x % 16) * 4 + x / 16;
            let z = (y % 16) * 4 + y / 16;
            two.insert((q[x], q[y]));
            three.insert((q[x], q[y], q[z]));
        }
        let n = reduced(&q).len();
        let groups = if n > 0 {
            4
        } else if with_five(j, &q) {
            5
        } else {
            return Err("no upper witness");
        };
        writeln!(
            out,
            "{j},{pairs},{},{},{width},{},{},{n},{groups}",
            second as u8,
            rect as u8,
            two.len(),
            three.len()
        )
        .unwrap();
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    const DATA: &str = include_str!("../../python/tables.tsv");

    #[test]
    fn compare_catalogue() {
        assert_eq!(
            census(DATA).unwrap(),
            include_str!("../../python/catalogue.csv")
        );
    }
    #[test]
    fn spectrum_and_control() {
        let q = parse(DATA).unwrap()[0].1;
        for (m, expected) in [
            (2, [7, 42, 5, 34, 1, 1]),
            (3, [32, 174, 24, 124, 2, 8]),
            (4, [124, 694, 100, 498, 6, 32]),
            (5, [504, 2780, 392, 1988, 28, 128]),
        ] {
            let mut profile = [0; 6];
            for inputs in observations(&q, m).values() {
                let i = [1, 2, 3, 4, 6, 8]
                    .iter()
                    .position(|&k| k == inputs.len())
                    .unwrap();
                profile[i] += 1;
            }
            assert_eq!(profile, expected);
        }
        let mut changed = q;
        for i in 4..8 {
            changed.swap(i, i + 12);
        }
        assert_eq!(fixed(&changed, 2), [2]);
        assert!(reduced(&changed).is_empty());
        assert!(!invertible(&[b'L'; 64]));
    }
    #[test]
    fn four_sets() {
        let q = parse(DATA).unwrap()[0].1;
        let mut check = BTreeSet::new();
        for p in reduced(&q) {
            assert_eq!(fixed(&p, 3), Vec::<usize>::new());
            assert_eq!(fixed(&p, 4), [4]);
            assert_eq!(observations(&p, 4).len(), 323);
            let parts: Vec<_> = (0..4)
                .map(|i| {
                    q.iter()
                        .zip(p)
                        .filter_map(|(s, k)| (k == i).then_some(*s as char))
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect::<String>()
                })
                .collect();
            check.insert(parts.join(" "));
        }
        let wanted: BTreeSet<_> = include_str!("../../python/partitions.csv")
            .lines()
            .filter(|s| s.starts_with("1,"))
            .map(|s| s.split(',').nth(1).unwrap().to_string())
            .collect();
        assert_eq!(check, wanted);
    }
    #[test]
    fn rejects_malformed_input() {
        assert_eq!(parse("transl_table\tAAs\n1\tABC"), Err("length"));
        assert_eq!(parse("transl_table\tAAs\n"), Err("catalogue size"));
        assert!(parse(&DATA.replace('*', "?")).is_err());
    }
}
