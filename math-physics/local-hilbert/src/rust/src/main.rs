//! Byte-comparable finite controls with no network or input files.
use local_hilbert_controls::{four, graphs, grid, probes, ranks, strict};
use std::io::{self, Write};
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut args = std::env::args().skip(1);
    match (args.next().as_deref(), args.next()) {
        (Some("grid"), None) => grid(&mut out)?,
        (Some("ranks"), None) => ranks(&mut out)?,
        (Some("graphs"), None) => graphs(&mut out)?,
        (Some("probes"), None) => probes(&mut out)?,
        (Some("four"), None) => four(&mut out)?,
        (Some("strict"), None) => strict(&mut out)?,
        _ => {
            eprintln!("Choose one table from grid, ranks, graphs, probes, strict, four.");
            std::process::exit(2);
        }
    }
    out.flush()
}
