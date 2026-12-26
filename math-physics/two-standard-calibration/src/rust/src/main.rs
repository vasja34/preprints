//! Print the eleven exact control rows in ascending order of denominator.
fn main() {
    for i in 0..=10 {
        let [p, q, n, cap, a, b] =
            two_standard_calibration_controls::grid(i).expect("index in range");
        println!("{p} {q} {n} {cap} {a} {b}");
    }
}
