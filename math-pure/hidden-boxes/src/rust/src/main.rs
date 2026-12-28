fn main() {
    for mask in 0..8 {
        for [m, x, y, z, s, t, p, q] in
            hidden_boxes_controls::experiment(mask).expect("Admitted placement")
        {
            println!("{m} {x} {y} {z} {s} {t} {p} {q}");
        }
    }
}
