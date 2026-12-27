//! Print the exact finite control rows. See the crate guide for their units.
use microscope_telescope_controls::*;

fn main() {
    for prime in [2, 3, 5, 7] {
        for h in 1..=4 {
            for f in 1..=90 {
                println!("image {prime} {h} {f} {}", image_size(prime, h, f));
            }
        }
    }
    for key in 0..7_i32.pow(4) {
        let a = [1, 7, 49, 343].map(|q| key / q % 7 - 3);
        let [l, m, r] = [1, 2, 3].map(|s| price24(a, s));
        println!("cards {key} {l} {m} {r}");
    }
    for s in 1..=3 {
        for i in 0..=4 {
            let (a, b) = reports(s, i);
            println!("mass {s} {i} {a} {b}");
        }
    }
    for minus in 0..32 {
        for edges in 0..32 {
            println!("graph {minus} {edges} {}", unbalanced(minus, edges));
        }
    }
    for k in 1..=4 {
        for bits in 0..1 << (k * k) {
            println!(
                "binary {k} {bits} {} {}",
                kernel_size(bits, k),
                separated(bits, k)
            );
        }
    }
    for i in 0..6 {
        for j in i + 1..6 {
            println!("pair {i} {j} {}", atom_moves(i, j));
        }
    }
    for mask in 0..8 {
        println!("words {mask} {} {}", words(false, mask), words(true, mask));
    }
    println!("mask {} {}", mask_image(false), mask_image(true));
}
