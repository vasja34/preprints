use gaussian_groups_controls::{logs, records};

fn evaluate(args: &[String]) -> Option<[f64; 11]> {
    if args.len() != 6 {
        return None;
    }
    logs(
        args[0].parse().ok()?,
        args[1].parse().ok()?,
        args[2].parse().ok()?,
        args[3].parse().ok()?,
        args[4].parse().ok()?,
        args[5].parse().ok()?,
    )
}
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.is_empty() {
        for s in records() {
            println!("{s}");
        }
    } else if let Some(row) = evaluate(&args) {
        println!("{}", row.map(|x| format!("{x:.16e}")).join(" "));
    } else {
        eprintln!(
            "Expected ell h a u w d with valid parameters and in-range floating-point outputs."
        );
        std::process::exit(2);
    }
}
