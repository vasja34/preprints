use std::fs::{File, create_dir_all};
use std::io::{BufWriter, Write};

fn perm(r: &[u64], i: usize) -> Vec<u64> {
    const PERMS: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    match r.len() {
        1 => r.to_vec(),
        2 => vec![r[i], r[1 - i]],
        _ => PERMS[i].iter().map(|j| r[*j]).collect(),
    }
}
fn products(x: &[u64], y: &[u64]) -> Vec<u64> {
    x.iter().zip(y).map(|(a, b)| a * b).collect()
}
fn sorted(mut x: Vec<u64>) -> Vec<u64> {
    x.sort_unstable();
    x
}
fn text(v: &[u64]) -> String {
    v.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")
}
fn groups(r: usize) -> Vec<Vec<u64>> {
    let mut v = vec![vec![]];
    for _ in 0..r {
        let mut u = Vec::new();
        for a in &v {
            for b in a.last().unwrap_or(&0) + 1..=12 {
                let mut t = a.clone();
                t.push(b);
                u.push(t);
            }
        }
        v = u;
    }
    v
}
fn file(name: &str, header: &str) -> BufWriter<File> {
    let mut f = BufWriter::new(File::create(format!("out/{name}.csv")).unwrap());
    writeln!(f, "{header}").unwrap();
    f
}
fn main() {
    use growth_and_matching_controls::words;
    create_dir_all("out").unwrap();
    let mut counts = file(
        "triple_counts",
        "arity,inputs,length_sets,comparisons,coincidences",
    );
    let mut hits = file(
        "triple_hits",
        "inputs,first,second,products_first,products_second,ratio_num,ratio_den",
    );
    for r in 1..=3 {
        let rows = groups(r);
        let m = [1, 1, 2, 6][r];
        let (mut n, mut h) = (0u64, 0u64);
        for x in &rows {
            for lengths in &rows {
                for i in 0..m {
                    let a = perm(lengths, i);
                    let pa = products(x, &a);
                    let ord = sorted(pa.clone());
                    for j in i + 1..m {
                        let b = perm(lengths, j);
                        let pb = products(x, &b);
                        n += 1;
                        if ord != sorted(pb.clone()) {
                            continue;
                        }
                        assert_eq!(r, 3);
                        h += 1;
                        let idx = |k: usize| a.iter().position(|&v| v == b[k]).unwrap();
                        let v = idx(0);
                        let w = idx(v);
                        assert!(v != 0 && w != 0 && v != w && idx(w) == 0);
                        assert_eq!(a[0] * x[w], a[v] * x[v]);
                        assert_eq!(a[0] * x[0], a[w] * x[v]);
                        writeln!(
                            hits,
                            "{},{},{},{},{},{},{}",
                            text(x),
                            text(&a),
                            text(&b),
                            text(&pa),
                            text(&pb),
                            a[0],
                            x[v]
                        )
                        .unwrap();
                    }
                }
            }
        }
        writeln!(counts, "{r},{},{},{n},{h}", rows.len(), rows.len()).unwrap();
        println!("{r} inputs, {n} pairs, {h} coincidences");
    }
    let mut trades = file(
        "triple_assignments",
        "inputs,multiplier,lengths,budgets,common_budget_list",
    );
    let mut n = 0;
    for x in groups(3) {
        for m in 1..=9 {
            let lengths = x.iter().map(|i| i * m).collect::<Vec<_>>();
            let base = sorted(products(&x, &perm(&lengths, 3)));
            for i in 0..6 {
                let a = perm(&lengths, i);
                let p = products(&x, &a);
                let ok = sorted(p.clone()) == base;
                assert_eq!(ok, i == 3 || i == 4);
                writeln!(
                    trades,
                    "{},{m},{},{},{}",
                    text(&x),
                    text(&a),
                    text(&p),
                    u8::from(ok)
                )
                .unwrap();
                n += 1;
            }
        }
    }
    let mut toy = file(
        "triple_toy",
        "assignment,input,length,budget,source_value,target_value,agrees",
    );
    for (label, i) in [("first", 3), ("second", 4)] {
        let v = perm(&[1, 2, 3], i);
        for x in 1..=3 {
            let k = v[x as usize - 1];
            let s = 1 + u64::from(x == 2);
            let z = x * k;
            let t = 1 + u64::from(z == 2);
            writeln!(toy, "{label},{x},{k},{z},{s},{t},{}", u8::from(s == t)).unwrap();
        }
    }
    println!("{n} labelled assignments and six toy rows");
    let mut prices = file("words", "slots,budget,tuples");
    for k in 0..=12 {
        for m in 0..=144 {
            writeln!(prices, "{k},{m},{}", words(k, m).unwrap()).unwrap();
        }
    }
}
