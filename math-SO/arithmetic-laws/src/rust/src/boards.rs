//! Direct construction and literal comparison on the names.
//! Internally, each vector in a list of columns is one image.
use std::fmt::Write;
type Pair = (i64, i64);
pub type Op = [i64; 4];
pub type Column = Vec<i64>;

pub struct Board {
    rules: Vec<(usize, usize)>,
    labels: Vec<Pair>,
    flow: Column,
    u: Column,
    vertical: Column,
    level: i64,
}

struct Lift {
    signed: Vec<Column>,
    columns: Vec<Column>,
    offset: i64,
    least: i64,
}

impl Board {
    fn split(&self, col: &[i64]) -> Column {
        let mut out = vec![0; self.rules.len()];
        for (&x, &(l, r)) in col.iter().zip(&self.rules) {
            out[l] += x;
            out[r] += x;
        }
        out
    }
    fn read(&self, col: &[i64]) -> Pair {
        col.iter()
            .zip(&self.labels)
            .fold((0, 0), |(s, t), (&x, &(p, q))| (s + x * p, t + x * q))
    }
    fn verify(&self) {
        let n = self.rules.len();
        assert_eq!(self.labels.len(), n);
        for v in [&self.u, &self.vertical, &self.flow] {
            assert_eq!(v.len(), n);
        }
        for (i, &(l, r)) in self.rules.iter().enumerate() {
            assert_eq!(
                self.labels[i],
                (
                    self.labels[l].0 + self.labels[r].0,
                    self.labels[l].1 + self.labels[r].1
                )
            );
        }
        for v in [&self.u, &self.vertical] {
            assert_eq!(self.split(v), *v);
        }
        assert_eq!(self.read(&self.u), (1, 0));
        assert_eq!(self.read(&self.vertical), (0, self.level));
        assert_eq!(self.read(&self.flow), (0, 0));
        assert!(self.flow.iter().all(|&x| x > 0));
        assert_eq!(
            self.split(&self.flow),
            self.flow.iter().map(|v| 2 * v).collect::<Column>()
        );
    }
    fn check(&self, [a, b, c, d]: Op, cols: &[Column]) {
        for (j, &(l, r)) in self.rules.iter().enumerate() {
            let (x, y) = self.labels[j];
            assert_eq!(self.read(&cols[j]), (a * x + b * y, c * x + d * y));
            assert_eq!(
                self.split(&cols[j]),
                cols[l]
                    .iter()
                    .zip(&cols[r])
                    .map(|(a, b)| a + b)
                    .collect::<Column>()
            );
        }
    }
    fn lift(&self, op: Op) -> Lift {
        let [a, b, c, d] = op;
        let mut signed = vec![];
        let scale = if self.level == 0 {
            assert_eq!(c, 0);
            0
        } else {
            assert_eq!(c % self.level, 0);
            c / self.level
        };
        let mut offset = 0;
        for (j, &(x, y)) in self.labels.iter().enumerate() {
            let col = (0..self.rules.len())
                .map(|i| {
                    let z = d * i64::from(i == j)
                        + ((a - d) * x + b * y) * self.u[i]
                        + scale * x * self.vertical[i];
                    offset = offset.max(1 + (-z).div_euclid(self.flow[i]));
                    z
                })
                .collect::<Column>();
            signed.push(col);
        }
        self.check(op, &signed);
        let columns = signed
            .iter()
            .map(|v| {
                v.iter()
                    .zip(&self.flow)
                    .map(|(x, h)| x + offset * h)
                    .collect()
            })
            .collect::<Vec<Column>>();
        let least = *columns.iter().flatten().min().unwrap();
        assert!(least > 0);
        self.check(op, &columns);
        Lift {
            signed,
            columns,
            offset,
            least,
        }
    }
    pub fn summary(&self, op: Op) -> (i64, i64) {
        let v = self.lift(op);
        (v.offset, v.least)
    }
    pub fn details(&self, [a, b, c, d]: Op) -> String {
        let v = self.lift([a, b, c, d]);
        let mut out =
            String::from("level,a,b,c,d,parent,left,right,u,e,offset,h,signed,positive\n");
        for (j, &(x, y)) in self.labels.iter().enumerate() {
            let (l, r) = self.rules[j];
            writeln!(
                out,
                "{},{a},{b},{c},{d},{j},{l},{r},{x},{y},{},{},{},{}",
                self.level,
                v.offset,
                self.flow[j],
                words(&v.signed[j]),
                words(&v.columns[j])
            )
            .unwrap();
        }
        out
    }
}

fn words(v: &[i64]) -> String {
    v.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")
}

pub fn five() -> Board {
    let v = Board {
        rules: vec![(0, 3), (1, 3), (2, 3), (0, 4), (1, 2)],
        labels: vec![(-1, -2), (1, 1), (0, 1), (0, 0), (1, 2)],
        flow: vec![2, 1, 1, 2, 1],
        u: vec![0, 1, -1, 0, 0],
        vertical: vec![-1, -1, 2, 0, 0],
        level: 3,
    };
    v.verify();
    v
}

/// The m+6 names of the printed construction.
pub fn ladder(m: usize) -> Board {
    let mut rules = vec![(0, 3), (1, 3), (2, 4), (0, 2), (1, 5 + m), (5, 4)];
    let mut labels = vec![
        (-1, -1),
        (0, -(m as i64) - 1),
        (1, 1),
        (0, 0),
        (0, 0),
        (0, 1),
    ];
    let mut u = vec![0, 0, 1, 0, 0, -1];
    let mut vertical = vec![1, -1, 1, 0, 0, -1];
    let mut flow = vec![1_i64 << m; 6];
    for j in 1..=m {
        rules.push((5, j + 4));
        labels.push((0, j as i64 + 1));
        flow.push(1_i64 << (j - 1));
    }
    u.resize(m + 6, 0);
    vertical.resize(m + 6, 0);
    let board = Board {
        rules,
        labels,
        flow,
        u,
        vertical,
        level: m as i64,
    };
    board.verify();
    board
}

/// The shorter archived realization, in its own parent order.
pub fn archive(m: i64) -> Board {
    let (rules, labels) = crate::compressed::family(m);
    let n = rules.len();
    let mut u = vec![0; n];
    u[2] = 1;
    u[3] = -1;
    let mut vertical = u.clone();
    vertical[0] = 1;
    vertical[1] = -1;
    let mut flow = vec![0; n];
    flow[..6].fill(1_i64 << n);
    let head = rules[5].1;
    if head >= 6 {
        flow[head] += flow[5] / 2;
    }
    for j in (6..n).rev() {
        for i in [rules[j].0, rules[j].1] {
            if i >= 6 {
                flow[i] += flow[j] / 2;
            }
        }
    }
    let board = Board {
        rules,
        labels,
        flow,
        u,
        vertical,
        level: m,
    };
    board.verify();
    board
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn least_positive_offset() {
        let v = five().lift([0, -1, 3, 0]);
        assert_eq!(v.offset, 5);
        assert_eq!(v.columns[0], [11, 8, 1, 10, 5]);
        assert_eq!(v.columns[2], [10, 4, 6, 10, 5]);
    }
    #[test]
    fn longer_names() {
        for m in 0..=48 {
            ladder(m).lift([2, -1, m as i64, 1]);
        }
    }
    #[test]
    #[should_panic]
    fn forbidden() {
        five().lift([0, -1, 1, 0]);
    }
}
