//! Command-line runner for the zero-dependency `cache-barriers-controls` crate.

use cache_barriers_controls::full_report_json;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "--help" || a == "-h") {
        println!("Usage: cache-barriers-controls [--json]");
        return;
    }
    println!("{}", full_report_json());
}
