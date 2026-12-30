//! Literal return trees and direct verification of integral substitutions.
use std::collections::BTreeMap;
use std::{env, error::Error};
const COUNTS: [[usize; 2]; 2] = [[2, 1], [1, 1]];
const WIDTH: usize = 32;
const LIMIT: usize = 32768;
const DIVISORS: [usize; 4] = [1, 2, 3, 6];
type Tree = Vec<(String, usize)>;
type Pair = [usize; 2];
type Outcome<T> = Result<T, Box<dyn Error>>;
#[derive(Clone, Copy)]
struct Pattern {
    reverse: usize,
    code: usize,
    sums: Pair,
}

fn extend(tree: &mut Tree, pos: usize, n: usize, packet: usize) {
    let (mut path, old) = tree.remove(pos);
    for i in 0..n {
        tree.insert(pos + i, (format!("{path}0"), packet));
        path.push('1');
    }
    tree.insert(pos + n, (path, old));
}
fn tree(i: usize, s: usize, reverse: usize, mut code: usize) -> Tree {
    let k = 6 / s;
    let mut row = vec![(String::new(), i)];
    extend(&mut row, 0, k - 1, i);
    for j in [reverse, 1 - reverse] {
        for _ in usize::from(j == i)..s * COUNTS[i][j] {
            let pos = code % row.len();
            code /= row.len();
            extend(&mut row, pos, k, j);
        }
    }
    row
}
fn choices(i: usize, s: usize) -> BTreeMap<Pair, Pattern> {
    let mut map = BTreeMap::new();
    for reverse in 0..2 {
        for code in 0..LIMIT {
            let mut sums = [0; 2];
            for (path, j) in tree(i, s, reverse, code) {
                sums[j] += path.len();
            }
            map.entry([sums[0] % s, sums[1] % s]).or_insert(Pattern {
                reverse,
                code,
                sums,
            });
            if map.len() == s * s {
                return map;
            }
        }
    }
    map
}
fn central(a: &Pattern, b: &Pattern) -> [i64; 4] {
    let [x, y] = a.sums.map(|d| d as i64);
    let [z, w] = b.sums.map(|d| d as i64);
    // Transpose of adj(I+D) U on coordinate columns.
    [2 * (1 + w) - y, 1 + x - 2 * z, 1 + w - y, 1 + x - z]
}
fn select(s: usize) -> Outcome<[Pattern; 2]> {
    let first = choices(0, s);
    let second = choices(1, s);
    let m = s as i64;
    for a in first.values() {
        for b in second.values() {
            let [x, y, z, w] = central(a, b);
            if (y + z) % m == 0 && (w - x - 3 * z) % m == 0 && (1..=m).any(|i| (i * z - 1) % m == 0)
            {
                return Ok([*a, *b]);
            }
        }
    }
    Err(format!("no suitable patterns for s={s}").into())
}
struct Table {
    children: [Pair; WIDTH],
    projection: [[i64; 2]; WIDTH],
}

fn assemble(s: usize, chosen: &[Pattern; 2]) -> Outcome<Table> {
    let mut tab = Table {
        children: [[0; 2]; WIDTH],
        projection: [[0; 2]; WIDTH],
    };
    let mut next = 4;
    for (i, trial) in chosen.iter().enumerate() {
        for h in 0..2 {
            let v = 2 * i + h;
            tab.children[v] = [v, next];
            tab.projection[v][i] = if h == 0 { 1 } else { -5 };
        }
        let mut at = BTreeMap::new();
        let mut left = COUNTS[i];
        let leaves = tree(i, s, trial.reverse, trial.code);
        for (path, j) in &leaves {
            let prime = usize::from(left[*j] > 0);
            left[*j] -= prime;
            at.insert(path.clone(), 2 * j + prime);
        }
        assert_eq!(left, [0, 0]);
        let mut nodes = Vec::new();
        for (path, _) in &leaves {
            for k in 0..path.len() {
                let key = path[..k].to_owned();
                if let std::collections::btree_map::Entry::Vacant(e) = at.entry(key) {
                    nodes.push((e.key().clone(), next));
                    e.insert(next);
                    next += 1;
                }
            }
        }
        for (key, v) in nodes {
            let child = |b| at.get(&format!("{key}{b}")).copied().ok_or("missing child");
            tab.children[v] = [child(0)?, child(1)?];
        }
    }
    assert_eq!(next, WIDTH);
    for v in (4..WIDTH).rev() {
        let [a, b] = tab.children[v];
        for j in 0..2 {
            tab.projection[v][j] = tab.projection[a][j] + tab.projection[b][j];
        }
    }
    for (v, &[a, b]) in tab.children.iter().enumerate() {
        for j in 0..2 {
            assert_eq!(
                tab.projection[v][j],
                tab.projection[a][j] + tab.projection[b][j]
            );
        }
    }
    for reverse in [false, true] {
        let mut found = [false; WIDTH];
        found[0] = true;
        for _ in 0..WIDTH {
            for (v, pair) in tab.children.iter().enumerate() {
                for &w in pair {
                    let (a, b) = if reverse { (w, v) } else { (v, w) };
                    found[b] |= found[a];
                }
            }
        }
        assert!(found.iter().all(|seen| *seen));
    }
    Ok(tab)
}

fn display(s: usize, chosen: &[Pattern; 2]) {
    let [a, b, c, d] = central(&chosen[0], &chosen[1]);
    let output = |t: &Pattern| format!("{},{},{},{}", t.reverse, t.code, t.sums[0], t.sums[1]);
    let count = (0..6_i64.pow(4))
        .filter(|n| {
            let [x, y, z, w] = [n / 216, (n / 36) % 6, (n / 6) % 6, n % 6];
            (y + z) % s as i64 == 0 && (w - x - 3 * z) % s as i64 == 0
        })
        .count();
    assert_eq!(count, 1296 / (s * s));
    println!(
        "{s},{},{},{},{a},{b},{c},{d},{count}",
        6 / s,
        output(&chosen[0]),
        output(&chosen[1])
    );
}
fn confirm(s: usize, tab: &Table) -> Outcome<()> {
    let source = std::fs::read_to_string("lifts.csv")?;
    let mut all = [[[0_i64; WIDTH]; WIDTH]; 8];
    let mut which = 0;
    for line in source.lines().skip(1) {
        let mut f = line.split(',');
        let level = f.next().ok_or("level")?.parse::<usize>()?;
        if level != s {
            continue;
        }
        let j = f.next().ok_or("generator")?.parse::<usize>()?;
        let k = f.next().ok_or("parent")?.parse::<usize>()?;
        if j >= 8 || k >= WIDTH || which != j * WIDTH + k {
            return Err("column order".into());
        }
        let values = f
            .next()
            .ok_or("column")?
            .split_whitespace()
            .map(str::parse::<i64>)
            .collect::<Result<Vec<_>, _>>()?;
        if values.len() != WIDTH || f.next().is_some() {
            return Err("column width".into());
        }
        all[j][k].copy_from_slice(&values);
        which += 1;
    }
    assert_eq!(which, 8 * WIDTH);
    let m = s as i64;
    let targets = [
        [1, 0, 0, 1],
        [0, -1, 1, 3],
        [m, 0, 0, 0],
        [0, m, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ];
    for (j, sub) in all.iter().enumerate() {
        let [a, b, c, d] = targets[j];
        let eq = |x: i64, y: i64| if j < 4 { x == y } else { (x - y) % 6 == 0 };
        if j == 4 && s > 1 {
            assert_ne!((a - d + 3 * c) % m, 0);
        }
        for (k, col) in sub.iter().enumerate() {
            let [v, w] = tab.children[k];
            let [u, t] = tab.projection[k];
            let mut actual = [0; WIDTH];
            let mut pair = [0; 2];
            for (i, &value) in col.iter().enumerate() {
                assert!(if j < 4 {
                    value > 0
                } else {
                    (0..6).contains(&value)
                });
                for child in tab.children[i] {
                    actual[child] += value;
                }
                for (total, q) in pair.iter_mut().zip(tab.projection[i]) {
                    *total += q * value;
                }
            }
            for (z, &x) in actual.iter().enumerate() {
                assert!(eq(x, sub[v][z] + sub[w][z]));
            }
            assert!(eq(pair[0], a * u + b * t) && eq(pair[1], c * u + d * t));
        }
    }
    println!("PASS level {s}, 4 strictly positive lifts and 4 residue lifts, 256 columns");
    Ok(())
}

fn main() -> Outcome<()> {
    let which = env::args().nth(1).ok_or("choose a table")?;
    match which.as_str() {
        "patterns" => {
            println!("s,k,reverse0,code0,d00,d01,reverse1,code1,d10,d11,v00,v01,v10,v11,size")
        }
        "children" => println!("s,parent,first,second,u,v"),
        "verify" => {}
        _ => return Err("unknown table".into()),
    }
    for s in DIVISORS {
        let chosen = select(s)?;
        let tab = assemble(s, &chosen)?;
        if which == "verify" {
            confirm(s, &tab)?;
        }
        if which == "patterns" {
            display(s, &chosen);
        }
        if which == "children" {
            for (i, [a, b]) in tab.children.iter().enumerate() {
                let [u, v] = tab.projection[i];
                println!("{s},{i},{a},{b},{u},{v}");
            }
        }
    }
    Ok(())
}
