use one_tail_controls::{angular, quadratic, rows};
use std::io::{self, Write};
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for d in 0..45 {
        write!(out, "angle {d}")?;
        for x in angular(d).unwrap() {
            write!(out, " {x}")?;
        }
        writeln!(out)?;
    }
    for a in rows() {
        for b in rows() {
            write!(out, "table")?;
            for x in a.into_iter().chain(b) {
                write!(out, " {x}")?;
            }
            let (labels, counts) = quadratic(a, b).unwrap();
            write!(out, " {labels}")?;
            for x in counts {
                write!(out, " {x}")?;
            }
            writeln!(out)?;
        }
    }
    out.flush()
}
