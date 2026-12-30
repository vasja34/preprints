//! Independent bit-set controls for the frozen catalogue.
#[cfg(test)]
mod checks {
    use std::collections::{BTreeMap, BTreeSet, HashMap};
    type Table = &'static [u8];
    fn tables() -> BTreeMap<usize, Table> {
        include_str!("../../python/tables.tsv")
            .lines()
            .skip(1)
            .map(|s| {
                let (k, row) = s.split_once('\t').unwrap();
                assert_eq!(row.len(), 64);
                (k.parse().unwrap(), row.as_bytes())
            })
            .collect()
    }
    fn bits(mut b: u64) -> impl Iterator<Item = usize> {
        std::iter::from_fn(move || {
            if b == 0 {
                None
            } else {
                let k = b.trailing_zeros();
                b &= b - 1;
                Some(k as usize)
            }
        })
    }
    fn parse(s: &str) -> u64 {
        s.split_whitespace()
            .map(|i| 1u64 << i.parse::<usize>().unwrap())
            .sum()
    }
    fn sig(q: Table, m: usize) -> u64 {
        (0..64).fold(0, |b, i| b | ((q[i] == q[i ^ m]) as u64) << i)
    }
    fn across(a: u64, b: u64) -> u64 {
        bits(a).fold(0, |v, i| bits(b).fold(v, |w, j| w | 1 << (i ^ j)))
    }
    fn cuts(q: Table) -> Vec<u64> {
        let mut blocks = [0u64; 128];
        for (i, &x) in q.iter().enumerate() {
            blocks[x as usize] |= 1 << i
        }
        let mut out = vec![];
        for (i, &b) in blocks.iter().enumerate().filter(|t| *t.1 != 0) {
            for &c in &blocks[..i] {
                if c != 0 {
                    out.push(across(b, c))
                }
            }
            let mut a = (b - 1) & b;
            while a != 0 {
                if a < b ^ a {
                    out.push(across(a, b ^ a))
                }
                a = (a - 1) & b
            }
        }
        out
    }
    // Partition covers by the first chosen element of the current requirement.
    // The exclusion of earlier alternatives counts each optimum just once.
    fn best(mut r: Vec<u64>, memo: &mut HashMap<Vec<u64>, (u32, u64)>) -> (u32, u64) {
        if r.is_empty() {
            return (0, 1);
        }
        if r.contains(&0) {
            return (100, 0);
        }
        r.sort_by_key(|&b| (b.count_ones(), b));
        if let Some(&v) = memo.get(&r) {
            return v;
        }
        let mut excluded = 0;
        let mut ret = (100, 0);
        for i in bits(r[0]) {
            let bit = 1 << i;
            let (n, count) = best(
                r.iter()
                    .filter(|&&x| x & bit == 0)
                    .map(|x| x & !excluded)
                    .collect(),
                memo,
            );
            match (n + 1).cmp(&ret.0) {
                std::cmp::Ordering::Less => ret = (n + 1, count),
                std::cmp::Ordering::Equal => ret.1 += count,
                _ => (),
            }
            excluded |= bit;
        }
        memo.insert(r, ret);
        ret
    }
    #[test]
    fn fixed_designs() {
        let q = tables();
        for line in include_str!("../../python/costs.csv").lines().skip(1) {
            let a: Vec<_> = line.split(',').collect();
            let raw = match a[0] {
                "common" => q.values().flat_map(|&v| cuts(v)).collect(),
                "promise" => {
                    let reps: Vec<_> = q
                        .values()
                        .map(|&v| (1..64).map(|m| sig(v, m)).collect::<Vec<_>>())
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect();
                    let mut r = vec![];
                    for (i, b) in reps.iter().enumerate() {
                        for c in &reps[..i] {
                            r.push(
                                (1..64)
                                    .filter(|&m| b[m - 1] != c[m - 1])
                                    .map(|m| 1u64 << m)
                                    .sum(),
                            )
                        }
                    }
                    r
                }
                k => cuts(q[&k.parse::<usize>().unwrap()]),
            };
            let unique: BTreeSet<_> = raw.iter().copied().collect();
            let small: Vec<_> = unique
                .iter()
                .copied()
                .filter(|&b| !unique.iter().any(|&c| c != b && c & b == c))
                .collect();
            let (cost, ways) = best(small.clone(), &mut HashMap::new());
            let pick = parse(a[6]);
            assert_eq!(pick.count_ones(), cost);
            assert!(raw.iter().all(|&b| b & pick != 0));
            assert_eq!(
                a[1..6],
                [
                    raw.len() as u64,
                    unique.len() as u64,
                    small.len() as u64,
                    cost as u64,
                    ways
                ]
                .map(|x| x.to_string())
            );
            let key = if a[0] == "1" { "standard" } else { a[0] };
            if matches!(key, "common" | "standard" | "promise") {
                let listed: BTreeSet<_> = include_str!("../../python/choices.csv")
                    .lines()
                    .filter_map(|line| line.split_once(','))
                    .filter(|x| x.0 == key)
                    .map(|x| parse(x.1))
                    .collect();
                assert_eq!(listed, small.into_iter().collect());
            }
        }
    }
    fn depth(state: u64, rows: &[Vec<u64>], memo: &mut HashMap<u64, u32>) -> u32 {
        if state.count_ones() == 1 {
            return 0;
        }
        if let Some(&d) = memo.get(&state) {
            return d;
        }
        let mut d = 100;
        for r in rows {
            let mut parts = BTreeMap::new();
            for i in bits(state) {
                *parts.entry(r[i]).or_insert(0u64) |= 1 << i
            }
            if parts.len() > 1 {
                let next = parts.values().map(|&v| depth(v, rows, memo)).max().unwrap();
                d = d.min(1 + next);
            }
        }
        memo.insert(state, d);
        d
    }
    #[test]
    fn optimal_adaptive_depth() {
        let q = tables();
        let mut live = 0u64;
        let mut seen = BTreeSet::new();
        for (&id, &v) in &q {
            let code: Vec<_> = (0..64)
                .map(|i| v.iter().position(|&x| x == v[i]).unwrap())
                .collect();
            if seen.insert(code) {
                live |= 1 << id
            }
        }
        let rows: Vec<_> = (1..64)
            .map(|m| {
                let mut r = vec![0; 34];
                for (&i, &v) in &q {
                    r[i] = sig(v, m)
                }
                r
            })
            .collect();
        assert_eq!(live.count_ones(), 25);
        let mut memo = HashMap::new();
        assert_eq!(depth(live, &rows, &mut memo), 4);
        assert_eq!(depth(parse("1 4 6 10 25"), &rows, &mut memo), 4);
        for line in include_str!("../../python/tree.csv").lines().skip(1) {
            let a: Vec<_> = line.split(',').collect();
            let m = a[2].parse::<usize>().unwrap();
            let branch = bits(parse(a[1]))
                .filter(|&i| {
                    (0..64)
                        .filter(|&j| j < (j ^ m))
                        .map(|j| b'0' + ((rows[m - 1][i] >> j) & 1) as u8)
                        .eq(a[3].bytes())
                })
                .fold(0, |s, i| s | 1 << i);
            assert_eq!(branch, parse(a[4]));
        }
    }
    #[test]
    fn local_without_matching_formula() {
        let q = tables()[&1];
        let mut reach = [0u64; 64];
        let mut different = [0u64; 64];
        for i in 0..64 {
            for j in 0..64 {
                if [3, 12, 48].iter().any(|m| (i ^ j) & m == 0) {
                    if q[i] == q[j] {
                        reach[i] |= 1 << j
                    } else {
                        different[i] |= 1 << j
                    }
                }
            }
        }
        for k in 0..64 {
            for i in 0..64 {
                if reach[i] >> k & 1 == 1 {
                    reach[i] |= reach[k]
                }
            }
        }
        let blocks: Vec<_> = reach
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        assert_eq!(blocks.len(), 21);
        fn assign(classes: &[u64], forbid: &[u64], bins: &mut Vec<u64>, hist: &mut [usize]) {
            if let Some((&b, rest)) = classes.split_first() {
                let excluded = bits(b).fold(0, |a, i| a | forbid[i]);
                for i in 0..bins.len() {
                    if excluded & bins[i] == 0 {
                        bins[i] |= b;
                        assign(rest, forbid, bins, hist);
                        bins[i] ^= b;
                    }
                }
                bins.push(b);
                assign(rest, forbid, bins, hist);
                bins.pop();
            } else {
                hist[bins.len()] += 1
            }
        }
        let mut hist = [0; 22];
        assign(&blocks, &different, &mut vec![], &mut hist);
        assert_eq!(&hist[17..], &[60, 114, 65, 14, 1]);
        assert_eq!(hist.iter().sum::<usize>(), 254);
    }
    #[test]
    fn reports_and_loss() {
        let q = tables();
        for line in include_str!("../../python/sites.csv").lines().skip(1) {
            let a: Vec<_> = line.split(',').collect();
            let v = q[&a[0].parse::<usize>().unwrap()];
            let step = [16, 4, 1][a[1].parse::<usize>().unwrap() - 1];
            let base: Vec<_> = (0..64).filter(|i| i / step % 4 == 0).collect();
            let different = |x: usize, y: usize| {
                base.iter()
                    .enumerate()
                    .filter(|&(_, &b)| v[b + x * step] != v[b + y * step])
                    .map(|(i, _)| 1u64 << i)
                    .sum::<u64>()
            };
            let mut needs = vec![];
            for x in 0..4 {
                for y in 0..x {
                    let d = different(x, y);
                    let p = d | different(x ^ 2, y ^ 2);
                    assert_eq!(d == 0, a[2].as_bytes()[x] == a[2].as_bytes()[y]);
                    assert_eq!(p == 0, a[3].as_bytes()[x] == a[3].as_bytes()[y]);
                    if p != 0 {
                        needs.push(p)
                    }
                }
            }
            let first = parse(a[6]);
            assert!(needs.iter().all(|&v| v & first != 0));
            assert_eq!(
                best(needs, &mut HashMap::new()),
                (a[5].parse().unwrap(), a[7].parse().unwrap())
            );
        }
        for line in include_str!("../../python/loss.csv").lines().skip(1) {
            let a: Vec<_> = line.split(',').collect();
            let v = q[&a[0].parse::<usize>().unwrap()];
            for j in 0..4 {
                let mut counts = BTreeMap::new();
                for (i, &label) in v.iter().enumerate() {
                    let key =
                        [i / 16, i / 4 % 4, i % 4]
                            .into_iter()
                            .enumerate()
                            .fold(0, |k, (s, x)| {
                                k * 4
                                    + if s == j || j == 3 {
                                        (a[1].as_bytes()[x] - b'0') as usize
                                    } else {
                                        x
                                    }
                            });
                    counts.entry(key).or_insert([0u32; 128])[label as usize] += 1;
                }
                let kept: u32 = counts.values().map(|c| c.iter().max().unwrap()).sum();
                assert_eq!((64 - kept).to_string(), a[j + 2]);
            }
        }
    }
}
