use local_prices_controls::{boundary, profile};
use std::io::{self, Write};
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for key in 0..18 {
        for ([u, a, b, c, d], count) in profile(key).unwrap() {
            writeln!(out, "cell {key} {u} {a} {b} {c} {d} {count}")?;
        }
    }
    for d in 1..=25 {
        for m in 2 * d..=3 * d {
            write!(out, "range {d} {m}")?;
            for (num, den) in boundary(d, m).unwrap() {
                write!(out, " {num} {den}")?;
            }
            writeln!(out)?;
        }
    }
    out.flush()
}
