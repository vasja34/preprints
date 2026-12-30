//! A deterministic observer. Only ask receives the hidden entries.
use crate::area::roots;
use std::fmt::Write;

type Test = (i64, i64);
type Group = (i64, Vec<Test>);

fn prime(p: i64) -> bool {
    p > 1 && (2..=p.isqrt()).all(|q| p % q != 0)
}

/// Each pair means (modulus, shift).
fn lists(m: i64, t: i64, n: i64, h: i64) -> Vec<Group> {
    let mut groups: Vec<Group> = roots(m, t, n).into_iter().map(|s| (s, vec![])).collect();
    for p in (2..=h).filter(|&p| prime(p)) {
        for (s, list) in &mut groups {
            for j in 0..p {
                let r = *s + m * j;
                if (r * r - t * r + n) % (m * p) == 0 {
                    list.push((p, r));
                }
            }
        }
    }
    groups
}

fn plan(groups: &[Group]) -> (Vec<Group>, usize) {
    let mut active = groups
        .iter()
        .filter(|g| !g.1.is_empty())
        .cloned()
        .collect::<Vec<_>>();
    active.sort_by_key(|(s, l)| (std::cmp::Reverse(l.len()), *s));
    let bound = active
        .iter()
        .enumerate()
        .map(|(i, g)| g.1.len() + (i + 1).min(active.len() - 1))
        .max()
        .unwrap_or(0);
    (active, bound)
}

fn decide(groups: &[Group], ask: impl Fn(Test) -> bool) -> (bool, usize) {
    let mut bill = 0;
    for (j, (s, row)) in groups.iter().enumerate() {
        if j + 1 != groups.len() {
            bill += 1;
            if !ask((1, *s)) {
                continue;
            }
        }
        for &key in row {
            bill += 1;
            if ask(key) {
                return (false, bill);
            }
        }
        break;
    }
    (true, bill)
}

fn decode(m: i64, n: i64, j: i64, h: i64, ask: impl Fn(Test) -> bool) -> [i64; 4] {
    let mut found = None;
    for b in 1..=h {
        for r in 0..m * b {
            if ask((b, r)) {
                found = Some((b, r));
            }
        }
    }
    let (b, r) = found.expect("at least one successful question");
    let a = j - 1 - n - r;
    assert_eq!((a * r - n) % (m * b), 0);
    [a, b, (a * r - n) / b, r]
}

fn inspect(m: i64, t: i64, n: i64, h: i64) -> String {
    let groups = lists(m, t, n, h);
    if groups.is_empty() {
        return String::new();
    }
    let (order, budget) = plan(&groups);
    let mut peak = 0;
    let mut cases = 0;
    let mut depths = vec![0; groups.len()];
    for b in 1..=h {
        for label in roots(m * b, t, n) {
            let i = groups.iter().position(|(s, _)| *s == label % m).unwrap();
            cases += 1;
            for (k, d) in [(b, label), (-b, label - m * b), (b, label + 2 * m * b)] {
                let a = t - d;
                let c = (a * d - n) / k;
                assert_eq!(c % m, 0);
                assert_eq!(a * d - k * c, n);
                let ask = |(p, z): Test| k % p == 0 && (d - z) % (m * p) == 0;
                let (ok, bill) = decide(&order, ask);
                assert_eq!(ok, b == 1);
                let (yes, cost) = decide(&groups[i..=i], ask);
                assert_eq!(ok, yes);
                depths[i] = depths[i].max(cost);
                peak = peak.max(bill);
                let rep = decode(m, n, (1 + a) * (1 + d) - k * c, h, ask);
                assert_eq!(rep, [t - label, b, ((t - label) * label - n) / b, label]);
            }
        }
    }
    assert_eq!(budget, peak);
    let mut text = String::new();
    for ((s, row), val) in groups.iter().zip(depths) {
        assert_eq!(val, row.len());
        let keys = row
            .iter()
            .map(|(p, r)| format!("{p}:{r}"))
            .collect::<Vec<_>>()
            .join(" ");
        writeln!(
            text,
            "{m},{t},{n},{h},{cases},{s},{val},{},{budget},{keys}",
            order.len()
        )
        .unwrap();
    }
    text
}

pub fn run(input: Option<[i64; 4]>) -> String {
    let mut out = String::from("m,t,n,H,classes,s,known,active,withheld,tests\n");
    if let Some([m, t, n, h]) = input {
        out.push_str(&inspect(m, t, n, h));
        return out;
    }
    for m in 1..=12 {
        for t in 0..=1 {
            for n in 1..=12 {
                for h in 1..=6 {
                    out.push_str(&inspect(m, t, n, h));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn no_tests_or_inactive() {
        assert_eq!(plan(&lists(1, 0, 1, 1)).1, 0);
        assert_eq!(plan(&lists(4, 0, 4, 3)).1, 2);
        assert_eq!(plan(&lists(8, 0, 15, 3)).1, 5);
    }
    #[test]
    fn choose_the_last_of_four() {
        assert_eq!(plan(&lists(3, 0, 9, 3)).1, 4);
        assert_eq!(
            decode(3, 9, 10, 3, |(k, r)| 2 % k == 0 && (9 - r) % (3 * k) == 0),
            [-3, 2, -9, 3]
        );
    }
}
