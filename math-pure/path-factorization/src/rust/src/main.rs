//! Print the finite controls in a fixed order for the independent comparison.
use path_factorization_controls::{balanced, counts, invariant};
fn main() {
    for tag in invariant() {
        println!("{tag}");
    }
    for m in balanced() {
        println!("rule {m:04b}");
    }
    for n in 2..=12 {
        let [a, b, c, d] = counts(n).unwrap();
        println!("counts {n} {a} {b} {c} {d}");
    }
}
