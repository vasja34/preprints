//! Saturate factors of literal representatives, then close under both translations.
use std::collections::{BTreeMap, BTreeSet};
type State = (usize, usize);
struct Table {
    m: usize,
    p: usize,
    points: Vec<State>,
    idx: BTreeMap<State, usize>,
    factors: Vec<Vec<State>>,
    shifts: Vec<State>,
}
fn ids<T: Ord>(values: impl Iterator<Item = T>) -> Vec<usize> {
    let mut map = BTreeMap::new();
    values
        .map(|s| {
            let next = map.len();
            *map.entry(s).or_insert(next)
        })
        .collect()
}
impl Table {
    fn index(&self, c: usize, n: usize) -> usize {
        let m = self.m;
        let p = self.p;
        let cut = m + 2;
        let j = if c >= m {
            n % p
        } else if n >= cut {
            cut + (n - cut) % p
        } else {
            n
        };
        self.idx[&(c.min(m + 1), j)]
    }
    fn splits(&self, c: usize, n: usize) -> Vec<State> {
        let cap = self.m + 2 + self.p;
        let mut result = BTreeSet::new();
        for i in 0..=c {
            for u in 0..cap {
                for v in 0..cap {
                    if i + u == 0 || c - i + v == 0 {
                        continue;
                    }
                    let matches = if c < self.m {
                        u + v == n
                    } else {
                        (u + v) % self.p == n
                    };
                    if matches {
                        result.insert((self.index(i, u), self.index(c - i, v)));
                    }
                }
            }
        }
        result.into_iter().collect()
    }
    fn new(m: usize, p: usize) -> Self {
        let mut a = Self {
            m,
            p,
            points: vec![],
            idx: BTreeMap::new(),
            factors: vec![],
            shifts: vec![],
        };
        for c in 0..=m + 1 {
            let cap = if c < m { m + 2 + p } else { p };
            for n in 0..cap {
                if c + n == 0 {
                    continue;
                }
                a.idx.insert((c, n), a.points.len());
                a.points.push((c, n));
            }
        }
        for &(c, n) in &a.points {
            a.shifts.push((a.index(c + 1, n), a.index(c, n + 1)));
            a.factors.push(a.splits(c, n));
        }
        a
    }
    fn predict(&self, k: usize, x: State) -> State {
        let (c, s) = x;
        let n = c + s;
        let m = self.m;
        if k <= m {
            return (n.min(k), 0);
        }
        if k == m + 1 {
            return if c >= m || n > m {
                (0, 0)
            } else {
                (n, usize::from(s == 0))
            };
        }
        if c > m {
            return (m + 1, 0);
        }
        if c == m {
            return (m, s);
        }
        (c, n.min(m + 2) * self.p + s % self.p)
    }

    fn verify(&self) {
        let mut partitions = vec![vec![0; self.points.len()]];
        for k in 1..=self.m + 2 {
            let raw = self.factors.iter().enumerate().map(|(j, splits)| {
                let tests = (1..k)
                    .map(|a| {
                        splits
                            .iter()
                            .map(|&(x, y)| (partitions[a][x], partitions[k - a][y]))
                            .collect::<BTreeSet<_>>()
                    })
                    .collect::<Vec<_>>();
                (partitions[k - 1][j], tests)
            });
            let mut classes = ids(raw);
            let direct = 1 + classes.iter().max().copied().unwrap_or(0);
            let mut rounds = 0;
            loop {
                let finer = ids(self
                    .shifts
                    .iter()
                    .enumerate()
                    .map(|(j, &(x, y))| (classes[j], classes[x], classes[y])));
                if finer == classes {
                    break;
                }
                classes = finer;
                rounds += 1;
                assert!(rounds <= self.points.len());
            }
            let prediction = ids(self.points.iter().map(|&x| self.predict(k, x)));
            assert_eq!(classes, prediction, "m={} p={} k={}", self.m, self.p, k);
            let size = 1 + classes.iter().max().copied().unwrap_or(0);
            if k <= self.m {
                assert_eq!(k, size);
            }
            if k == self.m + 1 {
                assert_eq!(size, 2 * self.m);
            }
            println!(
                "{},{},{k},{},{direct},{rounds},{size}",
                self.m,
                self.p,
                self.points.len()
            );
            partitions.push(classes);
        }
    }
}
pub fn run() {
    println!("threshold,period,leaves,representatives,before_context,refinement_rounds,classes");
    for m in 2..=7 {
        for p in 2..=5 {
            Table::new(m, p).verify();
        }
    }
}
