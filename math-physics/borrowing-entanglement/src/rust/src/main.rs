//! Write the full comparison grid to standard output.
use borrowing_entanglement_controls::compare;
use std::{
    env,
    io::{self, Write},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if env::args_os().nth(1).is_some() {
        return Err("this control takes no arguments".into());
    }
    let mut output = io::BufWriter::new(io::stdout().lock());
    writeln!(
        output,
        "k,n,method,q,peak,raw_dot,best_dot,delta,bound,scaled"
    )?;
    for k in [2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22] {
        for method in 0..=3 {
            output.write_all(compare(k, method)?.as_bytes())?;
        }
    }
    output.flush()?;
    Ok(())
}
