//! Run one deterministic comparison without network or file input.

use cubic_lifts_controls::{directions, first_hit, primes, quintic, signed};

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [name] if name == "pairs" => {
            println!("p,curves,failures,first_A,first_B");
            for p in primes() {
                let (total, failures, a, b) = first_hit(p);
                println!("{p},{total},{failures},{a},{b}");
            }
        }
        [name] if name == "density" => {
            println!("p,minimum,attained,sum,failures");
            for p in primes() {
                let (minimum, attained, sum, failures) = signed(p);
                println!("{p},{minimum},{attained},{sum},{failures}");
            }
        }
        [name] if name == "examples" => {
            println!("primitive_classes,quintic_lifts");
            println!("{},{}", directions(), quintic());
        }
        _ => {
            eprintln!("Choose one of pairs, density or examples.");
            std::process::exit(2);
        }
    }
}
