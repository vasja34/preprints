//! Emit all three-level optima for the independent comparison.
fn main() {
    for (counts, cost) in hidden_dimension_controls::forest(10) {
        for c in counts {
            print!("{c} ");
        }
        println!("{cost}");
    }
}
