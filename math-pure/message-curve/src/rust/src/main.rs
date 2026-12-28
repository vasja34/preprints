use message_curve_controls::{contact, coordinates, gap, group_pairs, prices};
use std::io::{self, Write};

fn main() -> io::Result<()> {
    let mut file = io::BufWriter::new(io::stdout().lock());
    for key in 0..2 {
        for i in 0..625 {
            let w = [i / 125, i / 25 % 5, i / 5 % 5, i % 5];
            let r = coordinates(key, w);
            let ([a, b, c, d, e], sq) = prices(r);
            writeln!(file, "curve {key} {i} {a} {b} {c} {d} {e} {sq}")?;
            for j in 0..=12 {
                let [l, m, h, n] = gap(r, j);
                writeln!(file, "gap {key} {i} {j} {l} {m} {h} {n}")?;
            }
        }
        writeln!(file, "cut {key} {}", contact(key))?;
    }
    for k in [3, 4] {
        let (different, table) = group_pairs(k);
        for (i, j, joint, meet) in table {
            writeln!(file, "group {k} {different} {i} {j} {joint} {meet}")?;
        }
    }
    file.flush()
}
