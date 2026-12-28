use three_marks_controls::{clocks, gap, heights, visible};

fn main() {
    for m in [1, 2, 6, 24, 36, 72, 84, 128] {
        for p in [2, 3, 5] {
            for k in 1..=5 {
                let (u, v) = visible(m, p, k);
                println!("window {m} {p} {k} {u} {v}");
            }
        }
    }
    for m in [2i64, 3, 4, 6] {
        for a in 1..=3 {
            for flag in 0..=1 {
                let [x, y, z] = heights(m, m.pow(a), flag == 1);
                println!("lift {m} {a} {flag} {x} {y} {z}");
            }
        }
    }
    for n in [1, 2, 3, 6, 24, 36] {
        for a in [
            (2, 16, false),
            (3, 81, true),
            (6, 216, false),
            (7, 343, true),
        ] {
            for b in [(2, 4, true), (5, 125, false), (6, 1296, true)] {
                for i in 0..3 {
                    assert!(gap(a, b, n, i) > 0);
                    println!("pair {n} {} {} {i} 6", a.0, b.0);
                }
            }
        }
    }
    for k in 1..=33 {
        let (u, v) = clocks(k);
        println!("clock {k} {u} {v}");
    }
}
