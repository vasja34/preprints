// Structural checks for the Gram bound. No floating-point arithmetic.
use std::{collections::BTreeMap, fs::File, io::Write};
type Rules = Vec<[usize; 2]>;
fn det(mut a: Vec<Vec<i128>>) -> i128 {
    let n = a.len();
    let mut prev = 1;
    let mut sign = 1;
    for i in 0..n - 1 {
        let Some(p) = (i..n).find(|&p| a[p][i] != 0) else {
            return 0;
        };
        if p != i {
            sign = -sign;
            a.swap(p, i)
        }
        let d = a[i][i];
        for row in i + 1..n {
            for col in i + 1..n {
                let num = d * a[row][col] - a[row][i] * a[i][col];
                assert_eq!(num % prev, 0);
                a[row][col] = num / prev;
            }
        }
        prev = d;
    }
    sign * a[n - 1][n - 1]
}
fn merge(parts: &mut [usize], x: usize, y: usize) -> bool {
    let a = parts[x];
    let b = parts[y];
    if a == b {
        return false;
    }
    for v in parts {
        if *v == b {
            *v = a
        }
    }
    true
}
fn components(parts: &[usize]) -> usize {
    parts.iter().enumerate().filter(|&(i, &j)| i == j).count()
}
fn reachable(t: &Rules) -> bool {
    let mut masks: Vec<u32> = t
        .iter()
        .enumerate()
        .map(|(i, [a, b])| (1 << i) | (1 << a) | (1 << b))
        .collect();
    for i in 0..t.len() {
        let next = masks[i];
        for y in &mut masks {
            if *y & (1 << i) != 0 {
                *y |= next;
            }
        }
    }
    masks.iter().all(|&m| m == (1 << t.len()) - 1)
}
type GroupKey = (u8, usize, usize, usize);
type Extremum = (usize, i128, usize, usize);
#[derive(Default)]
struct Log {
    totals: BTreeMap<GroupKey, Extremum>,
    examples: BTreeMap<&'static str, Rules>,
}
fn observe(t: Rules, mode: u8, data: &mut Log) {
    if !reachable(&t) {
        assert_eq!(mode, 0);
        return;
    }
    let n = t.len();
    let mut b = vec![vec![0i128; n]; n];
    let mut loops = vec![false; n];
    for (i, &[j, k]) in t.iter().enumerate() {
        assert_ne!(j, k);
        b[i][i] += 1;
        b[j][i] -= 1;
        b[k][i] -= 1;
        loops[i] = t[i].contains(&i);
    }
    let mut h: Vec<_> = (0..n).collect();
    for i in 0..n {
        for j in 0..i {
            let product: i128 = b.iter().map(|v| v[i] * v[j]).sum();
            assert!(product.abs() <= 2);
            if product != 0 {
                merge(&mut h, i, j);
            }
        }
    }
    let c = components(&h);
    let l = loops.iter().filter(|&&x| x).count();
    let mut merged = h.clone();
    let mut types = [0usize; 2];
    if c >= 3 {
        for (x, &is_loop) in loops.iter().enumerate() {
            if !is_loop {
                continue;
            }
            let mut src = vec![];
            for i in 0..n {
                if t[i].contains(&x) && h[i] != h[x] && !src.contains(&h[i]) {
                    src.push(h[i]);
                    merge(&mut merged, x, i);
                }
            }
            assert!(src.len() <= 2);
        }
        let initial = components(&merged);
        assert!(initial + 3 * l >= c);
        let mut used = vec![false; n];
        for i in 0..n {
            let [j, k] = t[i];
            if loops[j] || loops[k] || !t[j].contains(&k) || !t[k].contains(&j) || h[i] == h[j] {
                continue;
            }
            assert_eq!(h[j], h[k]);
            if !merge(&mut merged, i, j) {
                continue;
            }
            assert!(!used[j] && !used[k]);
            used[j] = true;
            used[k] = true;
            let x = t[j][usize::from(t[j][0] == k)];
            let y = t[k][usize::from(t[k][0] == j)];
            types[usize::from(x == y)] += 1;
            let which = if x != y {
                "strong_pair"
            } else if loops[x] {
                "weak_loop"
            } else {
                "weak_pair"
            };
            data.examples.entry(which).or_insert_with(|| t.clone());
        }
        assert_eq!(components(&merged), 1);
        assert_eq!(initial, 1 + types[0] + types[1]);
    }

    let d = det(b).abs();
    let mut lucas = (2i128, 3i128);
    let mut recurrence = (1i128, 3i128);
    for _ in 1..n {
        lucas = (lucas.1, 3 * lucas.1 - lucas.0);
        recurrence = (recurrence.1, 3 * recurrence.1 - recurrence.0);
    }
    let z = 25 * d * d;
    assert!(z == 0 || z * z - 36 * lucas.1 * z + 1296 <= 0);
    if c == 1 {
        assert!(d * d <= recurrence.1);
    }
    if mode == 2 {
        let mut phi = (2i128, 1i128);
        for _ in 1..n {
            phi = (phi.1, phi.1 + phi.0);
        }
        assert_eq!(d, phi.1 - if n.is_multiple_of(2) { 2 } else { 0 });
    }
    if mode == 3 {
        assert_eq!(c, n / 3);
        assert_eq!(d, 4i128.pow((n / 3) as u32));
        assert_eq!(types, [0, n / 3 - 1]);
    }
    let stats = data.totals.entry((mode, n, c, l)).or_default();
    stats.0 += 1;
    stats.1 = stats.1.max(d);
    stats.2 += types[0];
    stats.3 += types[1];
}
fn main() -> std::io::Result<()> {
    prescribed_actions_controls::destination()?;
    let mut data = Log::default();
    for n in 2..=5usize {
        let mut rows = vec![];
        for i in 0..n {
            for j in i + 1..n {
                rows.push([i, j]);
            }
        }
        for mut code in 0..rows.len().pow(n as u32) {
            let t = (0..n)
                .map(|_| {
                    let row = rows[code % rows.len()];
                    code /= rows.len();
                    row
                })
                .collect();
            observe(t, 0, &mut data);
        }
    }
    let mut seed = 20261229u64;
    for n in 3..=16usize {
        for _ in 0..512 {
            let t = (0..n)
                .map(|i| {
                    seed = (seed * 48271) % 2147483647;
                    let j = (i + 1) % n;
                    let q = seed as usize % (n - 1);
                    [j, q + usize::from(q >= j)]
                })
                .collect();
            observe(t, 1, &mut data);
        }
        observe(
            (0..n).map(|i| [(i + 1) % n, (i + 2) % n]).collect(),
            2,
            &mut data,
        );
    }
    for m in 3..=5 {
        let mut t = vec![];
        for i in 0..m {
            let next = 3 * ((i + 1) % m);
            t.push([next + 1, next + 2]);
            t.push([3 * i + 2, 3 * i]);
            t.push([3 * i + 1, 3 * i]);
        }
        observe(t, 3, &mut data);
    }
    let mut out = File::create_new("distinct.csv").unwrap();
    writeln!(
        out,
        "mode,order,components,loops,count,max_abs_det,selected_I,selected_II"
    )
    .unwrap();
    for ((mode, n, c, l), (count, best, s, w)) in data.totals {
        writeln!(out, "{mode},{n},{c},{l},{count},{best},{s},{w}").unwrap();
    }
    let mut out = File::create_new("witnesses.csv").unwrap();
    writeln!(out, "kind,order,parent,left,right").unwrap();
    for (kind, t) in data.examples {
        for (i, [j, k]) in t.iter().enumerate() {
            writeln!(out, "{kind},{},{i},{j},{k}", t.len()).unwrap();
        }
    }
    println!("Binary distinct-child determinant controls passed.");
    Ok(())
}
