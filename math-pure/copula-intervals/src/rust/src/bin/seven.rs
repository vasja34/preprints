//! Width-one endpoint pairs of order seven. No external dependencies.
use std::io::{self, Write};
const N: usize = 7;
type Line = [i8; N + 1];
#[derive(Clone, Copy)]
struct Row {
    lo: Line,
    hi: Line,
    reach: u128,
}
fn possible(i: usize) -> Vec<Row> {
    let mut v = vec![];
    let cols = (0_u32..1 << N)
        .filter(|z| z.count_ones() as usize == i)
        .map(|z| {
            (
                z,
                std::array::from_fn::<_, { N + 1 }, _>(|j| (z & ((1 << j) - 1)).count_ones() as i8),
            )
        })
        .collect::<Vec<_>>();
    for &(_, lo) in &cols {
        for &(_, hi) in &cols {
            if !(0..=N).all(|j| (0..=1).contains(&(hi[j] - lo[j]))) {
                continue;
            }
            let mut reach = 0;
            for &(s, line) in &cols {
                if (0..=N).all(|j| (lo[j]..=hi[j]).contains(&line[j])) {
                    reach |= 1_u128 << s;
                }
            }
            v.push(Row { lo, hi, reach });
        }
    }
    v
}
fn compatible(p: Row, q: Row, adjacent: bool) -> bool {
    if adjacent
        && (0..=N).any(|j| {
            !(0..=1).contains(&(q.lo[j] - p.lo[j])) || !(0..=1).contains(&(q.hi[j] - p.hi[j]))
        })
    {
        return false;
    }
    for k in 0..N {
        for l in k + 1..=N {
            if p.hi[k] + q.lo[l] < p.lo[l] + q.lo[k]
                || p.lo[k] + q.hi[l] < p.lo[l] + q.lo[k]
                || p.hi[k] + q.hi[l] < p.hi[l] + q.lo[k]
                || p.hi[k] + q.hi[l] < p.lo[l] + q.hi[k]
            {
                return false;
            }
        }
    }
    true
}
fn extend(v: u128) -> u128 {
    let mut t = 0;
    for j in 0..N {
        let k = 1 << j;
        let mask = u128::MAX / ((1 << k) + 1);
        t |= (v & mask) << k;
    }
    t
}
struct Search<W: Write> {
    rows: Vec<Row>,
    next: Vec<Vec<usize>>,
    pairs: Vec<Vec<bool>>,
    out: W,
    counts: [u64; N + 1],
    gaps: u64,
}
impl<W: Write> Search<W> {
    fn walk(&mut self, i: usize, stack: &mut [usize; N + 1], reach: u128) -> io::Result<()> {
        let last = stack[i - 1];
        let reach = extend(reach);
        for k in 0..self.next[last].len() {
            let curr = self.next[last][k];
            if !(1..i - 1).all(|prev| self.pairs[curr][stack[prev]]) {
                continue;
            }
            self.counts[i] += 1;
            let hits = reach & self.rows[curr].reach;
            stack[i] = curr;
            if i == N - 1 {
                if hits == 0 {
                    self.gaps += 1;
                    for index in &stack[1..N] {
                        let r = self.rows[*index];
                        for j in 1..N {
                            self.out
                                .write_all(&[b'A' + (2 * r.lo[j] + (r.hi[j] - r.lo[j])) as u8])?;
                        }
                    }
                    self.out.write_all(b"\n")?;
                }
            } else {
                self.walk(i + 1, stack, hits)?;
            }
        }
        Ok(())
    }
}
fn main() -> io::Result<()> {
    let mut rows = vec![];
    let mut layers = vec![];
    for i in 0..=N {
        let l = rows.len();
        rows.extend(possible(i));
        layers.push(l..rows.len());
    }
    let mut next = vec![vec![]; rows.len()];
    let mut pairs = vec![vec![false; rows.len()]; rows.len()];
    for (i, here) in layers.iter().enumerate() {
        for (j, there) in layers.iter().enumerate().skip(i + 1) {
            for a in here.clone() {
                for b in there.clone() {
                    if compatible(rows[a], rows[b], j == i + 1) {
                        pairs[b][a] = true;
                        if j == i + 1 {
                            next[a].push(b);
                        }
                    }
                    if i == 0 || j == N {
                        assert!(pairs[b][a]);
                    }
                }
            }
        }
    }
    let mut search = Search {
        rows,
        next,
        pairs,
        counts: [0; N + 1],
        gaps: 0,
        out: io::BufWriter::new(io::stdout().lock()),
    };
    search.walk(1, &mut [0; N + 1], 1)?;
    eprintln!(
        "Valid row prefixes {:?} without permutation {}",
        search.counts, search.gaps
    );
    search.out.flush()
}
