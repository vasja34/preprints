use noisy_tomography_controls::{STEPS, solve, tail, threshold, trace};

fn main() {
    let arg = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "summary".to_owned());
    if arg == "grid" {
        for a in -2..=6 {
            for b in -2..=6 {
                for c in -2..=6 {
                    let (word, top) = trace([a, b, c], STEPS);
                    println!("{a}\t{b}\t{c}\t{word}\t{top}");
                }
            }
        }
        return;
    }
    if arg != "summary" {
        eprintln!("expected summary or grid");
        std::process::exit(2);
    }
    for g in 1..=4 {
        for unit in [false, true] {
            println!(
                "threshold\t{g}\t{}\t{:.16e}",
                u8::from(unit),
                threshold(g, unit)
            );
        }
    }
    for y in [
        [1., 1., 2.],
        [0., 0., 0.],
        [2.5, 2., 3.],
        [2.5, 2., 4.],
        [-1., 0., 3.],
        [2., 81. / 128., 32. / 9.],
    ] {
        let [a, c, b] = solve(y);
        println!("fit\t{a:.16e}\t{c:.16e}\t{b:.16e}");
    }
    for (e, n) in [(9. / 4., 3), (4. / 9., 5), (97. / 36., 5)] {
        for k in [0, -1, 1, -2, 2].into_iter().take(n) {
            let b = tail(e * (0.75_f64).powi(2 * k));
            println!("card\t{k}\t{b:.16e}");
        }
    }
}
