// Marked uniform-arity realizations. Compile with -C overflow-checks=on.
use std::{
    fs::File,
    io::{BufWriter, Write},
};
type Out = BufWriter<File>;
type Rules = Vec<Vec<usize>>;
fn out(name: &str, header: &str) -> Out {
    let mut f = BufWriter::new(File::create_new(name).unwrap());
    writeln!(f, "{header}").unwrap();
    f
}
fn list(r: &[usize]) -> String {
    r.iter().map(usize::to_string).collect::<Vec<_>>().join(" ")
}
fn injective(row: &[usize]) -> bool {
    (0..row.len()).all(|i| !row[..i].contains(&row[i]))
}
fn verify_edges(t: &Rules, b: usize) {
    let mut reverse = vec![vec![]; t.len()];
    for (i, row) in t.iter().enumerate() {
        assert_eq!(row.len(), b);
        assert!(injective(row));
        for &v in row {
            reverse[v].push(i);
        }
    }
    for g in [t, &reverse] {
        let mut seen = vec![false; g.len()];
        let mut todo = vec![0];
        while let Some(v) = todo.pop() {
            if !seen[v] {
                seen[v] = true;
                todo.extend(g[v].iter().copied());
            }
        }
        assert!(seen.iter().all(|&x| x));
    }
}
fn push(t: &mut Rules, row: Vec<usize>) -> usize {
    t.push(row);
    t.len() - 1
}
fn expand(t: &Rules, root: usize, atoms: usize) -> Vec<i64> {
    let mut frontier = vec![root];
    let mut cnt = vec![0; atoms];
    while let Some(i) = frontier.pop() {
        if i < atoms {
            cnt[i] += 1;
        } else {
            frontier.extend(t[i].iter().copied());
        }
    }
    cnt
}
fn table(b: usize, m: i64, tor: bool, summary: &mut Out, rows: &mut Out) {
    let h = b - 1;
    let s = 2 * h + 1;
    let root = 3 + s;
    let aux = root + s + 1;
    let mut t = vec![vec![]; aux];
    let mut data = vec![vec![0i64; s]; s + 1];
    // P1-P0 = Q1-Q2. P2-P0 = -m Q2 plus optionally Q3-Q2 of order four.
    data[1][0] = -1;
    data[1][1] = 1;
    data[2][1] = m;
    if tor {
        data[2][1] += 1;
        data[2][2] = -1;
    }
    for (j, v) in data.iter_mut().enumerate().skip(3) {
        let k = if tor && j == 3 { 4 } else { 1 };
        v[j - 1] = k;
        v[1] = -k;
    }
    let mut u = vec![8i64 + m; s];
    u[0] += (-1 - u.iter().sum::<i64>()).rem_euclid(h as i64);
    for j in 0..=s {
        let owner = if j == 0 { 0 } else { j + 2 };
        let pad: Vec<usize> = (3..root).filter(|&i| i != owner).take(h - 1).collect();
        let mut term = Vec::new();
        for i in 0..s {
            let d = u[i] + data[j][i] - i64::from(pad.contains(&(i + 3)));
            assert!(d > 0);
            for _ in 0..d {
                term.push(i + 3);
            }
        }
        let nr = term.len() / h;
        assert_eq!(term.len(), nr * h);
        let mut slots = vec![vec![]; nr];
        for (z, &q) in term.iter().enumerate() {
            slots[z % nr].push(q);
        }
        let mut child = if j <= 2 { j } else { 0 };
        for (i, mut slot) in slots.into_iter().enumerate() {
            slot.push(child);
            if i + 1 == nr {
                t[root + j] = slot;
            } else {
                child = push(&mut t, slot);
            }
        }
        let owners = if j == 0 { 0..3 } else { owner..owner + 1 };
        for i in owners {
            t[i] = vec![i, root + j];
            t[i].extend(&pad);
        }
    }
    verify_edges(&t, b);
    // Eliminate each actual tree and add the packet read from its actual owner.
    let mut reduced = vec![];
    for (j, row) in data.iter().enumerate().take(s + 1) {
        let mut v = expand(&t, root + j, root);
        let owner = if j == 0 { 0 } else { j + 2 };
        assert_eq!(t[owner][1], root + j);
        for &q in &t[owner][2..] {
            v[q] += 1;
        }
        assert_eq!(v.iter().sum::<i64>() % h as i64, 0);
        for (i, entry) in v.iter().enumerate().take(3) {
            assert_eq!(*entry, i64::from(i == if j > 2 { 0 } else { j }));
        }
        assert_eq!(
            v[3..]
                .iter()
                .zip(&u)
                .map(|(x, y)| x - y)
                .collect::<Vec<_>>(),
            *row
        );
        reduced.push(v);
    }
    assert_eq!(t[0][1..], t[1][1..]);
    assert_eq!(t[0][1..], t[2][1..]);
    let mut targets = vec![];
    for j in [1, 2] {
        let mut image = vec![0; t.len()];
        for &x in &t[j] {
            image[x] += 1;
        }
        for &x in &t[0] {
            image[x] -= 1;
        }
        let mut d = vec![0; t.len()];
        d[j] = 1;
        d[0] = -1;
        assert_eq!(image, d);
        let a: Vec<_> = reduced[0][3..]
            .iter()
            .zip(&reduced[j][3..])
            .map(|(x, y)| x - y)
            .collect();
        targets.push([
            a[0],
            a[1..].iter().sum(),
            if tor { a[2].rem_euclid(4) } else { 0 },
        ]);
    }
    assert_eq!(targets, vec![[1, -1, 0], [0, -m, i64::from(tor)]]);
    // Independence of packet columns after deleting pivot rows and columns.
    let mut det = 1;
    for j in 3..=s {
        let mut diag = 0;
        for i in 3..=s {
            let x = reduced[j][i + 2] - reduced[0][i + 2];
            if i == j {
                diag = x;
            } else {
                assert_eq!(x, 0);
            }
        }
        det *= diag;
    }
    assert_eq!(det, if tor { 4 } else { 1 });
    for (i, row) in t.iter().enumerate().skip(aux) {
        assert!(row.iter().all(|&j| j < root || (j >= aux && j < i)));
    }
    let k = if tor { 4 } else { 1 };
    writeln!(summary, "{b},{m},{k},{s},{},{det}", t.len()).unwrap();
    for (i, r) in t.iter().enumerate() {
        writeln!(rows, "{b},{m},{k},{i},{}", list(r)).unwrap();
    }
}
fn k_for(n: usize, b: usize) -> usize {
    let mut k = 1;
    while (b as u128).pow(2 * (k + 1) as u32) <= n as u128 {
        k += 1
    }
    k
}
fn digits(t: &mut Rules, b: usize, d: usize) -> Vec<usize> {
    let mut q = vec![b - 1];
    for i in 0..d {
        let mut row = (0..b - 1).collect::<Vec<_>>();
        row.push(q[i]);
        q.push(push(t, row));
    }
    q
}
fn increment(t: &mut Rules, b: usize, u: usize, d: usize, q: &[usize]) -> usize {
    if d == 0 {
        return u;
    }
    let mut row = vec![u, q[d - 1]];
    row.extend(0..b - 2);
    push(t, row)
}
fn repeat(b: usize, y: u128) -> (Rules, usize, usize) {
    let h = b - 1;
    let mut t = vec![vec![]; b];
    let n = (1 + y * h as u128).ilog(b as u128) as usize + 1;
    let k = k_for(n, b);
    let base = (b as u128).pow(k as u32);
    let c = (base - 1) / h as u128;
    let mut tail = y;
    let mut steps = vec![];
    while tail >= c {
        steps.push(((tail - c) % base) as usize);
        tail = (tail - c) / base;
    }
    let q = digits(&mut t, b, base as usize - 1);
    let mut z = q[tail as usize];
    for d in steps.into_iter().rev() {
        for _ in 0..k {
            z = push(&mut t, vec![z; b]);
        }
        z = increment(&mut t, b, z, d, &q);
    }
    (t, z, k)
}
fn distinct(b: usize, y: u128) -> (Rules, usize, usize) {
    let h = b - 1;
    let target = 1 + y * h as u128;
    let mut baseline = vec![1u128; b];
    loop {
        let a = baseline[baseline.len() - b..].iter().sum::<u128>();
        if a > target {
            break;
        }
        baseline.push(a);
    }
    let n = baseline.len() - b;
    let mut t = vec![vec![]; b];
    if n == 0 {
        return (t, b - 1, 1);
    }
    let k = k_for(n, 2);
    let mut impulse = vec![1u128];
    for j in 1..=n {
        impulse.push(impulse[j.saturating_sub(b)..j].iter().sum());
    }
    let mut deficit = (target - baseline[baseline.len() - 1]) / h as u128;
    let mut corrections = vec![0; n];
    for lag in (0..n).step_by(k).rev() {
        corrections[n - 1 - lag] = (deficit / impulse[lag]) as usize;
        deficit %= impulse[lag];
    }
    assert_eq!(deficit, 0);
    let q = digits(&mut t, b, *corrections.iter().max().unwrap());
    let mut active = (0..b).collect::<Vec<_>>();
    for d in corrections {
        let temp = push(&mut t, active[active.len() - b..].to_vec());
        active.push(increment(&mut t, b, temp, d, &q));
    }
    (t, *active.last().unwrap(), k)
}
fn check_circuit(b: usize, y: u128, mode: u8, summary: &mut Out, recipes: &mut Out) {
    let (t, z, k) = if mode == 1 {
        distinct(b, y)
    } else {
        repeat(b, y)
    };
    let mut seen = vec![false; t.len()];
    let mut todo = vec![z];
    while let Some(i) = todo.pop() {
        if !seen[i] {
            seen[i] = true;
            todo.extend(t[i].iter().copied());
        }
    }
    let mut weights = vec![1u128; b];
    for (i, r) in t.iter().enumerate().skip(b) {
        assert_eq!(r.len(), b);
        if mode == 1 {
            assert!(injective(r));
        }
        assert!(r.iter().all(|&j| j < i));
        weights.push(r.iter().map(|&j| weights[j]).sum());
    }
    assert_eq!(weights[z], 1 + y * (b - 1) as u128);
    let active = seen[b..].iter().filter(|&&v| v).count();
    writeln!(summary, "{b},{y},{mode},{k},{active}").unwrap();
    if y == 17 || y == 4096 {
        for (i, r) in t.iter().enumerate().skip(b) {
            if seen[i] {
                writeln!(recipes, "{b},{y},{mode},{z},{i},{},{}", list(r), weights[i]).unwrap();
            }
        }
    }
}
fn main() -> std::io::Result<()> {
    prescribed_actions_controls::destination()?;
    let mut summary = out(
        "marked.csv",
        "arity,m,torsion_order,coordinates,types,minor_abs",
    );
    let mut rows = out("rules.csv", "arity,m,torsion_order,parent,children");
    for b in 2..=5 {
        for y in [0, 1, 2, 3, 5, 11] {
            for tor in [false, true] {
                table(b, y * (b - 1) as i64, tor, &mut summary, &mut rows);
            }
        }
    }
    for h in 1usize..=20 {
        for m in 1..=100 {
            let possible = (0..h).any(|g| m * g % h == 0 && (0..h).any(|a| a * g % h == 1 % h));
            assert_eq!(possible, m % h == 0);
        }
    }
    let mut c = out("circuits.csv", "arity,m_over_h,distinct,block,active_nodes");
    let mut d = out(
        "recipes.csv",
        "arity,m_over_h,distinct,target_id,node_id,children,multiplicity",
    );
    for b in 2..=8 {
        for y in (0..=4096u128).chain((1..=1024u128).map(|j| 4097 + j * j * j * j * j)) {
            for mode in [0, 1] {
                check_circuit(b, y, mode, &mut c, &mut d);
            }
        }
    }
    println!("48 rule tables, 2000 obstruction cases, 71694 multiplicity circuits verified");
    Ok(())
}
