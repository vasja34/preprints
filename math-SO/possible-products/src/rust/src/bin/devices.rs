//! Compare six-bit projections under concealed distributive products.
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};

fn bar(word: &str) -> String {
    word.chars()
        .map(|x| match x {
            'A' => 'B',
            'B' => 'A',
            'C' => 'C',
            _ => panic!("type"),
        })
        .collect()
}
fn join(parts: &[&str]) -> String {
    let mut out = String::new();
    for w in parts {
        for c in w.chars() {
            if c == 'C' {
                continue;
            }
            if !out.is_empty() && !out.ends_with(c) {
                out.pop();
            } else {
                out.push(c);
            }
        }
    }
    if out.is_empty() { "C".into() } else { out }
}
fn ends(u: &str, x: &str) -> [String; 2] {
    [join(&[u, x]), join(&[u, &bar(x)])]
}
fn records(d: &str, rows: [&str; 3]) -> u64 {
    let mut ids = BTreeMap::new();
    let mut comparisons = Vec::new();
    for u in rows {
        for act in [d.to_string(), join(&[d, d])] {
            let code = ends(u, &act).map(|word| {
                let index = ids.len();
                *ids.entry(word).or_insert(index)
            });
            comparisons.push((1_usize << code[0]) | (1_usize << code[1]));
        }
    }
    let mut result = 0;
    for detector in 0_usize..(1 << ids.len()) {
        let mut key = 0;
        for edge in &comparisons {
            key = key * 2 + ((detector & edge).count_ones() & 1);
        }
        result |= 1_u64 << key;
    }
    result
}
fn step(u: &str, v: &str) -> u8 {
    u8::from(join(&[u, &bar(v)]).len() == 1 && u != v)
}
fn main() {
    let units = ["BBB", "BB", "B", "C", "A", "AA", "AAA"];
    let refset = records("A", ["C", "A", "AA"]);
    let mut f = BufWriter::new(File::create("devices.csv").unwrap());
    writeln!(f, "d,u,v,w,patterns,same,even,obstruction,uv,vw,uw,unital").unwrap();
    let (mut tried, mut matched) = (0, 0);
    for d in units {
        if d == "C" {
            continue;
        }
        for u in units {
            for v in units {
                for w in units {
                    if u == v || v == w || u == w {
                        continue;
                    }
                    let bits = records(d, [u, v, w]);
                    let bad = (0_u32..64)
                        .find(|&i| ((bits >> i) & 1) == 1 && (i & 0b100110).count_ones() % 2 == 1);
                    let witness = bad.map(|i| format!("{i:06b}")).unwrap_or_default();
                    let same = u8::from(bits == refset);
                    tried += 1;
                    matched += i32::from(same);
                    writeln!(
                        f,
                        "{d},{u},{v},{w},{},{same},{},{witness},{},{},{},{}",
                        bits.count_ones(),
                        u8::from(bad.is_none()),
                        step(u, v),
                        step(v, w),
                        step(u, w),
                        u8::from(d == "A" || d == "B")
                    )
                    .unwrap();
                }
            }
        }
    }
    assert_eq!(tried, 1260);
    f.flush().unwrap();
    println!("PASS Rust six-bit projections, {tried} assignments, {matched} matches");
}
