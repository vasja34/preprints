use internal_ranks_controls::{CASES, price, questions, table};
use std::io::{self, BufWriter, Write};
fn main() -> io::Result<()> {
    let mut out = BufWriter::new(io::stdout().lock());
    for (b, m) in CASES {
        for (i, j) in table(b, m).iter().enumerate() {
            writeln!(out, "word {b} {m} {i} {j}")?;
        }
    }
    let (x, y) = questions();
    for (tag, words) in [("X", x), ("Y", y)] {
        for v in words {
            writeln!(out, "mask {tag} {v}")?;
        }
    }
    for mut v in 0..625 {
        let mut g = [0; 4];
        for x in g.iter_mut().rev() {
            *x = v % 5 - 2;
            v /= 5;
        }
        let [a, b, c, d] = g;
        let (t, u) = price(g);
        writeln!(out, "grid {a} {b} {c} {d} {t} {u}")?;
    }
    out.flush()
}
