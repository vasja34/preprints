//! Emit one of three deterministic modular control tables.
use microscope_telescope_controls::{critical_table, nested_table, table};
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [] => print!("{}", table()),
        [arg] if arg == "--critical" => print!("{}", critical_table()),
        [arg] if arg == "--nested" => print!("{}", nested_table()),
        _ => {
            eprintln!("Expected no arguments, --critical or --nested");
            std::process::exit(2);
        }
    }
}
