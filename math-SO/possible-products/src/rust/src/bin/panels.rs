//! Direct classification using only the bit constraints on the visible window.
use std::collections::{BTreeMap, BTreeSet};
type Key = (usize, Vec<u64>);
fn word(k: i32) -> String {
    if k == 0 {
        "C".to_owned()
    } else {
        (if k > 0 { "A" } else { "B" }).repeat(k.unsigned_abs() as usize)
    }
}
fn signature(d: i32, s: &[i32]) -> Key {
    let mut parts: BTreeMap<i32, (i32, u64)> = BTreeMap::new();
    let mut masks = vec![];
    for (j, &u) in s.iter().enumerate() {
        for x in 1..=5 {
            let (a, b) = (u + d * x, u - d * x);
            let (p, h) = *parts.entry(a).or_insert((a, 0));
            let (q, k) = *parts.entry(b).or_insert((b, 0));
            let bit = h ^ k ^ (1u64 << (j * 5 + x as usize - 1));
            if p == q {
                masks.push(bit);
            } else {
                for (root, mark) in parts.values_mut() {
                    if *root == p {
                        *root = q;
                        *mark ^= bit;
                    }
                }
            }
        }
    }
    (s.len(), masks)
}
fn pack(d: i32, s: &[i32], sig: &Key) -> (usize, usize, usize, String) {
    let mut groups = BTreeMap::new();
    for (j, u) in s.iter().enumerate() {
        groups
            .entry(u.rem_euclid(d.abs()))
            .or_insert_with(Vec::new)
            .push(j);
    }
    let mut blocks: Vec<_> = groups.values().filter(|g| g.len() >= 3).cloned().collect();
    let loose = groups
        .values()
        .filter(|g| g.len() < 3)
        .flatten()
        .copied()
        .collect::<Vec<_>>();
    let visible = blocks.len();
    for part in loose.chunks(2) {
        blocks.push(part.to_vec());
    }
    let mut tests = String::new();
    for n in 1i32..=4 {
        if blocks.len() > n as usize {
            tests.push('-');
            continue;
        }
        for e in [n, -n] {
            let mut r = vec![0; s.len()];
            for (j, group) in blocks.iter().enumerate() {
                for (l, &i) in group.iter().enumerate() {
                    let local = if group.len() >= 3 {
                        (s[i] - s[group[0]]) / d
                    } else {
                        l as i32
                    };
                    r[i] = j as i32 + e * local;
                }
            }
            assert_eq!(r.iter().collect::<BTreeSet<_>>().len(), r.len());
            assert_eq!(signature(e, &r), *sig);
        }
        tests.push('+');
    }
    (visible, loose.len(), blocks.len().max(1), tests)
}
fn visit(s: &mut Vec<i32>, process: &mut impl FnMut(&[i32])) {
    process(s);
    for i in 0..=5 {
        if !s.contains(&i) {
            s.push(i);
            visit(s, process);
            s.pop();
        }
    }
}
fn show(parts: &[String]) -> String {
    if parts.is_empty() {
        "-".into()
    } else {
        parts.join(".")
    }
}
fn main() {
    let mode = std::env::args().nth(1).expect("panels or profiles");
    let full = mode == "panels";
    assert!(full || mode == "profiles");
    if full {
        println!("panel,d,settings,family,free_slots,equations");
    } else {
        println!("family,example,members,visible,loose,minimum,lengths");
    }
    let mut idx = BTreeMap::new();
    let mut profiles = vec![];
    let mut number = 0;
    visit(&mut vec![], &mut |s| {
        for d in [1, -1, 2, -2, 3, -3, 4, -4] {
            number += 1;
            let key = signature(d, s);
            let n = idx.len();
            let id = *idx.entry(key.clone()).or_insert_with(|| {
                profiles.push((number, 0, pack(d, s, &key)));
                n
            });
            profiles[id].1 += 1;
            if full {
                let names = show(&s.iter().map(|&x| word(x)).collect::<Vec<_>>());
                let eq = show(&key.1.iter().map(u64::to_string).collect::<Vec<_>>());
                println!(
                    "{number},{},{names},{},{},{eq}",
                    word(d),
                    id + 1,
                    5 * s.len() - key.1.len()
                );
            }
        }
    });
    if !full {
        for (i, (first, m, (b, f, k, t))) in profiles.iter().enumerate() {
            println!("{},{first},{m},{b},{f},{k},{t}", i + 1);
        }
    }
    assert_eq!(number, 15656);
}
