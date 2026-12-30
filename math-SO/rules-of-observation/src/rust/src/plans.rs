//! Generate the first admissible binary tree and independently minimize
//! rounded space at fixed width, with and without the reserved branch.
const MAX_C: usize = 24;
const MAX_K: usize = 48;
const MAX_T: usize = 7;

type Layer = Vec<Vec<Option<String>>>;

fn blank() -> Layer {
    vec![vec![None; MAX_K + 1]; MAX_C + 1]
}

fn cell(prev: &Layer, m: usize, c: usize, k: usize, d: usize) -> Option<String> {
    if c == 0 || k <= c || d == 0 {
        return None;
    }
    if c < m && c < 1 << d {
        return Some(c.to_string());
    }
    // Both left and right widths and totals must be positive.
    for b in 1..c {
        for j in 1..k {
            if let (Some(x), Some(y)) = (&prev[b][j], &prev[c - b][k - j]) {
                return Some(format!("({x}+{y})"));
            }
        }
    }
    None
}

fn advance(prev: &Layer, m: usize, d: usize) -> Layer {
    let mut next = blank();
    for (c, row) in next.iter_mut().enumerate().skip(1) {
        for (k, p) in row.iter_mut().enumerate().skip(1) {
            *p = cell(prev, m, c, k, d);
        }
    }
    next
}

#[derive(Debug, Clone)]
struct Allocation {
    slots: usize,
    sizes: Vec<usize>,
}

type Choices = Vec<Vec<Option<Allocation>>>;

fn allocations(m: usize) -> Choices {
    let mut paths: Choices = vec![vec![None; MAX_C + 1]; MAX_C + 1];
    for n in 0..=MAX_C {
        paths[n][0] = Some(Allocation {
            slots: 0,
            sizes: vec![],
        });
        if n == 0 {
            continue;
        }
        for c in 1..=MAX_C {
            for i in 1..=c.min(m - 1) {
                if let Some(rest) = &paths[n - 1][c - i] {
                    let s = rest.slots + (i + 1).next_power_of_two();
                    if paths[n][c].as_ref().is_none_or(|p| s < p.slots) {
                        let mut sizes = vec![i];
                        sizes.extend_from_slice(&rest.sizes);
                        paths[n][c] = Some(Allocation { slots: s, sizes });
                    }
                }
            }
        }
    }
    paths
}

/// A dash means no list fits the width. Keep the best list even on a slot failure.
fn attempt(paths: &Choices, r: usize, k: usize, w: usize, b: usize) -> (String, usize) {
    let n = r.min(k.saturating_sub(w + r));
    if let Some(p) = &paths[n][r] {
        assert!(w + r + p.sizes.len() <= k);
        let word = p
            .sizes
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("+");
        (word, p.slots + b)
    } else {
        ("-".to_string(), 0)
    }
}

pub fn run(single: Option<[usize; 4]>) {
    println!("threshold,level,leaves,depth,tree,ordinary,slots,residual,charged_slots,region");
    let mut conflict = 0;
    for m in 2usize..=12 {
        if single.map_or(m > 8, |x| m != x[0]) {
            continue;
        }
        let paths = allocations(m);
        let mut prev = blank();
        for t in 0..=MAX_T {
            if t > 0 {
                prev = advance(&prev, m, t);
            }
            if single.is_some_and(|x| t != x[3]) {
                continue;
            }
            for (c, row) in prev.iter().enumerate().skip(m) {
                for (k, tree) in row.iter().enumerate().skip(1) {
                    if single.map_or(k > 32, |x| [m, c, k, t] != x) {
                        continue;
                    }
                    let (u, s) = attempt(&paths, c, k, 0, 0);
                    let (v, q) =
                        attempt(&paths, c - m + 1, k, m + 3, 2 * (m + 2).next_power_of_two());
                    let pair = s != 0 && s <= 1 << t;
                    let ray = q != 0 && q <= 1 << t;
                    assert!(!ray || pair);
                    assert_eq!(pair, tree.is_some());
                    let region = if ray {
                        "intervals"
                    } else if pair {
                        "points"
                    } else {
                        "constants"
                    };
                    let code = tree.as_deref().unwrap_or("-");
                    println!("{m},{c},{k},{t},{code},{u},{s},{v},{q},{region}");
                    let base = 1usize << m.ilog2();
                    let depth = base.ilog2() + c.div_ceil(base - 1).next_power_of_two().ilog2();
                    if k == c + c.div_ceil(m - 1) && t == depth as usize && !pair {
                        conflict += 1;
                    }
                }
            }
        }
    }
    if single.is_none() {
        assert_eq!(conflict, 12);
    }
}

pub fn allowed([m, c, k, t]: [usize; 4]) -> bool {
    (2..=12).contains(&m) && (m..=MAX_C).contains(&c) && (1..=MAX_K).contains(&k) && t <= MAX_T
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn first_legal_tree() {
        let a = advance(&blank(), 2, 1);
        let b = advance(&a, 2, 2);
        assert_eq!(b[2][4].as_deref(), Some("(1+1)"));
        assert_eq!(b[2][3], None);
        assert_eq!(b[4][8], None);
        assert_eq!(advance(&b, 2, 3)[4][8].as_deref(), Some("((1+1)+(1+1))"));
    }

    #[test]
    fn incompatible_optima() {
        let a = allocations(5);
        assert_eq!(attempt(&a, 12, 15, 0, 0), ("4+4+4".into(), 24));
        assert_eq!(attempt(&a, 12, 16, 0, 0), ("3+3+3+3".into(), 16));
    }

    #[test]
    fn reserved_cost() {
        let a = allocations(2);
        assert_eq!(attempt(&a, 1, 6, 5, 8), ("-".into(), 0));
        assert_eq!(attempt(&a, 1, 7, 5, 8), ("1".into(), 10));
    }
}
