//! Independent bounded enumeration of labelled full binary trees.
use std::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};
enum Tree {
    Leaf(usize),
    Fork(Rc<Tree>, Rc<Tree>),
}

fn generate(mask: usize, memo: &mut [Vec<Rc<Tree>>]) -> Vec<Rc<Tree>> {
    if !memo[mask].is_empty() {
        return memo[mask].clone();
    }
    let mut v = Vec::new();
    let first = mask & mask.wrapping_neg();
    if mask == first {
        v.push(Rc::new(Tree::Leaf(first.trailing_zeros() as usize)));
    } else {
        let mut sub = (mask - 1) & mask;
        while sub != 0 {
            if sub & first != 0 {
                let left = generate(sub, memo);
                let right = generate(mask ^ sub, memo);
                for a in &left {
                    for b in &right {
                        v.push(Rc::new(Tree::Fork(a.clone(), b.clone())));
                    }
                }
            }
            sub = (sub - 1) & mask;
        }
    }
    memo[mask] = v.clone();
    v
}

fn annotate(t: &Tree, level: usize, dep: &mut [usize], common: &mut [Vec<usize>]) -> Vec<usize> {
    match t {
        Tree::Leaf(i) => {
            dep[*i] = level;
            vec![*i]
        }
        Tree::Fork(a, b) => {
            let mut va = annotate(a, level + 1, dep, common);
            let vb = annotate(b, level + 1, dep, common);
            for &i in &va {
                for &j in &vb {
                    common[i][j] = level;
                    common[j][i] = level;
                }
            }
            va.extend(vb);
            va
        }
    }
}

fn numbers(x: &[usize]) -> String {
    x.iter()
        .map(|v| {
            if *v == usize::MAX {
                "-1".into()
            } else {
                v.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}
struct Record {
    lca: Vec<usize>,
}
struct Pairs {
    ends: Vec<(usize, usize)>,
    bit: Vec<Vec<u32>>,
}
impl Pairs {
    fn new(m: usize) -> Self {
        let mut ends = Vec::new();
        let mut bit = vec![vec![0; m]; m];
        for (i, j) in (0..m).flat_map(|i| (i + 1..m).map(move |j| (i, j))) {
            bit[i][j] = 1u32 << ends.len();
            bit[j][i] = bit[i][j];
            ends.push((i, j));
        }
        Self { ends, bit }
    }
}
fn mass(depth: &[usize], x: usize) -> usize {
    1 << (depth.len() - depth[x])
}
fn rectangles(d: &[usize], p: &Pairs) -> BTreeSet<u32> {
    let mut masks = BTreeSet::new();
    for &(i, j) in &p.ends {
        if d[i] != d[j] {
            continue;
        }
        for y in 1usize..1 << d.len() {
            let mut total = 0;
            let mut mask = 0;
            for x in 0..d.len() {
                if (y >> x) & 1 == 0 {
                    continue;
                }
                if x == i || x == j || d[x] < d[i] {
                    mask = 0;
                    break;
                }
                total += mass(d, x);
                mask |= p.bit[i][x] | p.bit[j][x];
            }
            if mask != 0 && total == 2 * mass(d, i) {
                masks.insert(mask);
            }
        }
    }
    masks
}

fn criterion(d: &[usize], p: &Pairs, mask: u32) -> bool {
    for &(i, j) in &p.ends {
        if d[i] != d[j] {
            continue;
        }
        let eligible = (0..d.len()).filter(|&x| {
            x != i && x != j && d[x] >= d[i] && mask & (p.bit[i][x] | p.bit[j][x]) == 0
        });
        if eligible.map(|x| mass(d, x)).sum::<usize>() >= 2 * mass(d, i) {
            return false;
        }
    }
    true
}

fn check_profile(m: usize, total: usize, d: &[usize], g: &[Record], p: &Pairs) -> String {
    let rect = rectangles(d, p);
    let mut supports = BTreeSet::new();
    let mut exact = BTreeSet::new();
    let mut prices = vec![vec![1; p.ends.len()]];
    for v in 1..=7 {
        prices.push(
            p.ends
                .iter()
                .enumerate()
                .map(|(k, &(i, j))| {
                    (v * v * (k + 1) + (v + 1) * (i + 1) + 3 * (j + 1) + k * k) % (v + 3)
                })
                .collect(),
        );
    }
    let mut observed = [usize::MAX; 8];
    let mut absolute = [usize::MAX; 8];
    for y in 0..g.len() {
        for z in 0..y {
            let v = g[y]
                .lca
                .iter()
                .zip(&g[z].lca)
                .map(|(&x, &y)| x.abs_diff(y))
                .collect::<Vec<_>>();
            let mut support = 0;
            for (k, &delta) in v.iter().enumerate() {
                if delta != 0 {
                    support |= 1u32 << k;
                }
            }
            assert!(support != 0);
            assert!(rect.iter().any(|&r| r & support == r));
            supports.insert(support);
            if v.iter().all(|&delta| delta <= 1) {
                exact.insert(support);
            }
            for (h, a) in prices.iter().enumerate() {
                let mut cost = 0;
                let mut norm = 0;
                for (&amount, &delta) in a.iter().zip(&v) {
                    if delta != 0 {
                        cost += amount;
                        norm += amount * delta;
                    }
                }
                observed[h] = observed[h].min(cost);
                absolute[h] = absolute[h].min(norm);
            }
        }
    }
    assert!(rect.is_subset(&exact));
    assert_eq!(observed, absolute);
    for (h, a) in prices.iter().enumerate() {
        let best = rect
            .iter()
            .map(|&r| {
                a.iter()
                    .enumerate()
                    .filter(|(k, _)| r >> k & 1 != 0)
                    .map(|(_, &x)| x)
                    .sum::<usize>()
            })
            .min()
            .unwrap_or(usize::MAX);
        assert_eq!(best, observed[h]);
    }
    let mut valid = 0;
    let mut min = -1;
    let total_masks = if m <= 6 { 1u32 << p.ends.len() } else { 0 };
    for mask in 0..total_masks {
        let separated = supports.iter().all(|r| r & mask != 0);
        assert_eq!(separated, criterion(d, p, mask));
        if separated {
            valid += 1;
            let k = mask.count_ones() as i32;
            if min < 0 || k < min {
                min = k;
            }
        }
    }
    format!(
        "{m},{total},{},{},{},{},{},{total_masks},{valid},{min},{}",
        numbers(d),
        g.len(),
        g.len() * (g.len() - 1) / 2,
        supports.len(),
        rect.len(),
        numbers(&observed)
    )
}

/// Rebuild the complete small-profile table in lexicographic order.
pub fn census() -> String {
    let mut output = String::from(
        "m,all_labelled_trees,depths,retained,tree_pairs,distinct_supports,rectangles,masks_examined,masks_separating,minimum_queries,distances\n",
    );
    for m in 2..=8usize {
        let pairs = Pairs::new(m);
        let all = generate((1 << m) - 1, &mut vec![Vec::new(); 1 << m]);
        let total = all.len();
        assert_eq!(total, (1..=2 * m - 3).step_by(2).product::<usize>());
        let mut groups = BTreeMap::<Vec<usize>, Vec<Record>>::new();
        for tree in all {
            let mut dep = vec![0; m];
            let mut common = vec![vec![0; m]; m];
            annotate(&tree, 0, &mut dep, &mut common);
            if !dep.windows(2).all(|s| s[0] <= s[1]) {
                continue;
            }
            let lca = pairs.ends.iter().map(|&(i, j)| common[i][j]).collect();
            groups.entry(dep).or_default().push(Record { lca });
        }
        for (dep, g) in &groups {
            output.push_str(&check_profile(m, total, dep, g, &pairs));
            output.push('\n');
        }
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equality_and_repair() {
        let pairs = Pairs::new(5);
        let d = [2, 2, 2, 3, 3];
        assert!(!criterion(&d, &pairs, pairs.bit[0][1] | pairs.bit[3][4]));
        assert!(criterion(&d, &pairs, pairs.bit[0][1] | pairs.bit[0][2]));
        assert_eq!(rectangles(&d, &pairs).len(), 3);
        assert!(criterion(&[1, 2, 3, 3], &Pairs::new(4), 0));
    }

    #[test]
    fn all_rows() {
        assert_eq!(
            census(),
            include_str!("../../../tests/fixtures/profiles.csv")
        );
    }
}
