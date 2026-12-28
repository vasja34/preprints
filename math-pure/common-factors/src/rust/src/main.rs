use std::io::{self, Write};

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for [mask, p, bins, width, loss, gain, grid, exact] in common_factors_controls::all_grids() {
        writeln!(
            out,
            "{mask} {p} {bins} {width} {loss} {gain} {grid} {exact}"
        )?;
    }
    out.flush()
}
