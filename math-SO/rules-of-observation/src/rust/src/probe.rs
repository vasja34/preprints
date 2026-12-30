//! Probe the six output positions by word cancellation.
use std::collections::BTreeMap;
fn join(x: &str, y: &str) -> String {
    let mut r = String::new();
    for c in x.chars().chain(y.chars()).filter(|&c| c != 'C') {
        if r.is_empty() || r.ends_with(c) {
            r.push(c);
        } else {
            r.pop();
        }
    }
    if r.is_empty() {
        r.push('C');
    }
    r
}
fn opposite(x: &str) -> String {
    x.chars()
        .map(|c| match c {
            'A' => 'B',
            'B' => 'A',
            _ => 'C',
        })
        .collect()
}
fn test(d: &str, u: &str, v: &str, w: &str) -> ([u8; 6], bool) {
    let t = join(d, d);
    let e = [
        join(u, d),
        join(u, &opposite(d)),
        join(v, &t),
        join(v, &opposite(&t)),
        join(w, d),
        join(w, &opposite(d)),
    ];
    let ans = std::array::from_fn(|i| {
        e.chunks_exact(2)
            .fold(0, |x, p| 2 * x + u8::from(p.contains(&e[i])))
    });
    let yes = match ans[2] {
        3 => ans[0] == 5,
        6 => ans[4] == 5,
        _ => false,
    };
    assert_eq!(
        yes,
        [d, &opposite(d)]
            .iter()
            .any(|h| join(u, h) == v && join(v, h) == w)
    );
    (ans, yes)
}
fn menus(trials: &[([u8; 6], bool)]) {
    println!("selection,questions,transcripts,ambiguous,yes_id,no_id");
    for mask in 0u32..64 {
        let mut seen = BTreeMap::new();
        for (line, (x, answer)) in trials.iter().enumerate() {
            let key = (0..6)
                .filter(|j| mask & (32 >> j) != 0)
                .fold(0, |s, j| s * 8 + u32::from(x[j]));
            let ids = seen.entry(key).or_insert([0; 2]);
            if ids[*answer as usize] == 0 {
                ids[*answer as usize] = line + 1;
            }
        }
        let pairs: Vec<_> = seen.values().filter(|ids| !ids.contains(&0)).collect();
        let [no, yes] = pairs.first().map_or([0, 0], |a| **a);
        let outer = (mask & 0b110011).count_ones();
        let middle = mask & 0b001100 != 0;
        assert_eq!(pairs.is_empty(), outer == 4 || (middle && outer >= 2));
        assert!(mask.count_ones() > 2 || yes != 0);
        if mask == 0b101010 {
            assert_eq!(yes, 0);
        }
        println!(
            "{mask:06b},{},{},{},{yes},{no}",
            mask.count_ones(),
            seen.len(),
            pairs.len()
        );
    }
}
pub fn run(list: &str) {
    let mut names = vec!["C".to_string()];
    for k in 1..=5 {
        names.push("A".repeat(k));
        names.push("B".repeat(k));
    }
    assert!(list == "probe" || list == "menus");
    let mut trials = Vec::new();
    if list == "probe" {
        println!("trial,d,u,v,w,l_plus,l_minus,m_plus,m_minus,r_plus,r_minus,accept");
    }
    for d in &names[1..5] {
        for u in &names {
            for v in &names {
                for w in &names {
                    if u == v || u == w || v == w {
                        continue;
                    }
                    let (a, yes) = test(d, u, v, w);
                    trials.push((a, yes));
                    if list == "probe" {
                        print!("{},{d},{u},{v},{w}", trials.len());
                        for q in a {
                            print!(",{q:03b}");
                        }
                        println!(",{}", u8::from(yes));
                    }
                }
            }
        }
    }
    assert_eq!(trials.len(), 3960);
    if list == "menus" {
        menus(&trials);
    }
}
