//! Print the exact channel data for comparison with the Python enumeration.

fn main() {
    for (label, data) in four_quantum_channels_controls::report() {
        println!("{label}\t{data}");
    }
}
