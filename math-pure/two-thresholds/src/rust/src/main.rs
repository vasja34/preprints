use std::io::{self, BufWriter, Write};
use two_thresholds_controls::{FIELDS, N, coordinate, deck, half, region, scheduled, signs};
fn main() -> io::Result<()> {
    let mut out = BufWriter::new(io::stdout().lock());
    for (w, n) in deck().iter().enumerate() {
        writeln!(out, "window {w} {n}")?;
    }
    for p in FIELDS {
        for i in 0..6 {
            for w in 0..8 {
                writeln!(out, "signs {p} {i} {w} {}", signs(p, i, w))?;
            }
        }
    }
    for tag in ['O', 'P', 'Q'] {
        for p in FIELDS {
            for i in 0..3 {
                for j in 0..3 {
                    let (x, y) = half(tag, p, i, j);
                    writeln!(out, "half {tag} {p} {i} {j} {x} {y}")?;
                }
            }
        }
    }
    for w in 0_u32..512 {
        if w.count_ones() != 5 {
            continue;
        }
        for i in 0..3 {
            for j in 0..3 {
                let (x, y) = coordinate(w, i, j);
                writeln!(out, "mask {w} {i} {j} {x} {y}")?;
            }
        }
    }
    for r in 0..=N {
        for s in 0..=N - r {
            writeln!(out, "region {r} {s} {}", region(r, s))?;
        }
    }
    for w in 196..=N {
        for t in 0..=N {
            writeln!(out, "tail {w} {t} {}", scheduled(w, t))?;
        }
    }
    out.flush()
}
