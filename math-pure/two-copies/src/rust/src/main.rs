use two_copies_controls::{counts, labels, layers, populations};

fn main() {
    for d in [2, 7] {
        let a = labels(d);
        for (i, u) in a.iter().enumerate() {
            for (j, v) in a.iter().enumerate() {
                let (r, k) = counts(u, v);
                println!("pair {d} {i} {j} {r} {k}");
            }
        }
        let (r, k) = populations(&a);
        let mut left = 1_u64;
        let mut right = 1_u64;
        for n in 1..=10 {
            println!("repeat {d} {n} {left} {right}");
            left *= r as u64;
            right *= k as u64;
        }
    }
    for mut z in 0..3125 {
        let mut a = [0; 5];
        for u in a.iter_mut().rev() {
            *u = z % 5;
            z /= 5;
        }
        let (n, loss) = layers(a);
        let [i, j, k, l, m] = a;
        println!("length {i} {j} {k} {l} {m} {n} {loss}");
    }
}
