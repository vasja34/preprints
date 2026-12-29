//! Exact integer controls for a fixed suite of common-bound calculations.
//! The checked release build uses no external crates. Coordinates in a row
//! are consecutive integers and all its ordinates have a shared scale.

type Grid = Vec<Vec<i128>>;

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

fn fraction(x: i128, d: i128) -> String {
    assert!(d > 0);
    let a = gcd(x, d);
    format!("{}/{}", x / a, d / a)
}

fn record(key: &str, values: impl IntoIterator<Item = i128>, den: i128) {
    let mut line = key.to_owned();
    for x in values {
        line.push(' ');
        line.push_str(&fraction(x, den));
    }
    println!("{line}");
}

// Keep decreasing slopes. A middle point on or below a chord is redundant.
fn upper(row: &[i128], factor: i128) -> Vec<i128> {
    let mut vertices: Vec<usize> = Vec::new();
    for i in 0..row.len() {
        while let [.., a, b] = vertices.as_slice() {
            if (row[*b] - row[*a]) * (i - *b) as i128 > (row[i] - row[*b]) * (*b - *a) as i128 {
                break;
            }
            vertices.pop();
        }
        vertices.push(i);
    }
    let mut result = vec![factor * row[0]];
    for edge in vertices.windows(2) {
        let (a, b) = (edge[0], edge[1]);
        assert_eq!(factor % (b - a) as i128, 0);
        let slope = (row[b] - row[a]) * (factor / (b - a) as i128);
        for x in a + 1..=b {
            result.push(factor * row[a] + slope * (x - a) as i128);
        }
    }
    result
}

fn start(k: usize, mode: i128) -> Grid {
    // All values have denominator 64 k^2. Extend each gap maximum by one observation.
    let mut rows = vec![vec![0; k + 1]; k + 1];
    let n = k as i128;
    for x in 0..=n {
        let i = x as usize;
        let mut peak = i128::MIN;
        for t in x..=n {
            let j = t as usize;
            let noise = match mode {
                2 if j.is_multiple_of(2) => 1,
                2 => -1,
                _ if j == 1 && k > 1 => mode,
                _ => 0,
            };
            peak = peak.max(64 * t * (n - t) - noise * n * n);
            rows[i][j] = (64 * x * n).min(64 * t * n - peak);
            rows[j][i] = rows[i][j];
        }
    }
    rows
}

fn sweeps(k: usize, mode: i128) {
    let n = k as i128;
    let factor = (1..=n).fold(1, |a, b| a / gcd(a, b) * b);
    let mut scale = 64 * n * n;
    let mut table = start(k, mode);
    for step in 0..=6 {
        record(
            &format!("grid {k} {mode} {step}"),
            table.iter().flatten().copied(),
            scale,
        );
        if step % 2 == 0 {
            let mut delta = 0;
            for row in &mut table {
                let new = upper(row, factor);
                if step > 0 {
                    for (old, y) in row.iter().zip(&new) {
                        delta = delta.max(y - old * factor);
                    }
                }
                *row = new;
            }
            if step > 0 {
                record(
                    &format!("defect {k} {mode} {}", step / 2),
                    [delta],
                    factor * scale,
                );
            }
        } else {
            for i in 0..=k {
                let column: Vec<_> = table.iter().map(|r| r[i]).collect();
                for (row, y) in table.iter_mut().zip(upper(&column, factor)) {
                    row[i] = y;
                }
            }
        }
        scale *= factor;
    }
}

fn contacts(s: i128, n: i128) -> String {
    // On the integer square of side (s n)^2, intersect the previous line
    // with y=i^2, then interpolate the next line to x=i^2.
    let unit = s * n;
    let (mut num, mut den) = (0, 1);
    let mut line = format!("contact {s} {n}");
    for i in 1..=n {
        let left = (i - 1).pow(2);
        let right = unit * i;
        let cut = i * i;
        let base = left * den + (cut - unit * (i - 1)) * num;
        let slope = cut * den - base;
        let run = (right - left) * den;
        let height = base * (right - cut) + (cut - left) * cut * den;
        for (x, d) in [
            (slope, run),
            (base, unit * unit * den),
            (height, unit * unit * run),
        ] {
            line.push(' ');
            line.push_str(&fraction(x, d));
        }
        let a = gcd(slope, run);
        (num, den) = (slope / a, run / a);
    }
    line
}

fn signed() {
    // Diagonal value in a product block is x minus (x-l)(r-x)/(r-l).
    // Cuts and endpoints are in 32nds. Use 192nds for the masses.
    let value = |l: i128, r: i128, x: i128| 6 * x - 6 * (x - l) * (r - x) / (r - l);
    let a = value(7, 9, 8);
    let b = value(8, 20, 10);
    let cross = 6 * (10_i128 - 2).clamp(0, 8);
    let top = start(4, 0);
    let mass = top[1][1] + top[2][2] - top[1][2] - top[2][1];
    assert_eq!(mass * 192 % (64 * 16), 0);
    record(
        "signed",
        [mass * 192 / (64 * 16), a, b, cross, a + b - 2 * cross],
        192,
    );
}

fn extension(n: i128, k: i128, half: i128) {
    let mut values = Vec::new();
    for y in 0..=n {
        for x in 0..=n {
            let m = x.min(y) * n;
            let cushion = 2 * (x * n.min(k * y) + y * n.min(k * x));
            values.push((2 * m).min(half * m + cushion));
        }
    }
    record(&format!("tail {n} {k} {half}"), values, 2 * n * n);
}

// For a cut j/16 and ten halvings, all abscissae use exactly this common scale.
// In this suite den < 2^16 and each squared comparison uses fewer than 96 bits.
const SCALE: i128 = 1 << 14;

fn reading(v: i128, u: i128, den: i128, up: bool) -> i128 {
    // Search for the largest j with j/den <= G, comparing it to the capped
    // section by squaring two nonnegative quantities. No integer root is used.
    let compare = |j: i128| {
        if v * SCALE <= u * u {
            return (j * SCALE).cmp(&(v * den));
        }
        let left = 3 * j * SCALE * SCALE + den * v * u;
        let right = den * (v + 3 * u);
        (left * left).cmp(&(v * SCALE * right * right))
    };
    let (mut low, mut high) = (0, den + 1);
    while low + 1 < high {
        let j = (low + high) / 2;
        if compare(j).is_gt() {
            high = j;
        } else {
            low = j;
        }
    }
    low + i128::from(up && compare(low).is_lt())
}

fn inverse_trace(j: i128, den: i128, up: bool) -> Vec<i128> {
    let z = j * SCALE / 16;
    let (mut a, mut b) = (0, z);
    let mut data = Vec::new();
    for _ in 0..10 {
        let t = (a + b) / 2;
        let l = reading(z - t, z, den, up);
        let r = reading(z, z + t, den, up);
        if (z - t) * den <= (l + 1) * SCALE || z * den <= (r + 1) * SCALE {
            b = t;
        } else {
            a = t;
        }
        data.extend([t * den, l * SCALE, r * SCALE, a * den, b * den]);
    }
    data
}

/// Emit the fixed, bounded suite in the order documented in the control notes.
pub fn emit() {
    for k in 1..=10 {
        for mode in [0, 1, -1, 2] {
            sweeps(k, mode);
        }
    }
    for s in 2..=8 {
        for n in 1..=10 {
            println!("{}", contacts(s, n));
        }
    }
    signed();
    for n in [4, 8, 16] {
        for k in [1, 2, 4] {
            for half in 0..=2 {
                extension(n, k, half);
            }
        }
    }
    for j in 1..=4 {
        for den in [252, 4092, 65532] {
            for up in [false, true] {
                record(
                    &format!("inverse {j} {den} {}", u8::from(up)),
                    inverse_trace(j, den, up),
                    SCALE * den,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inverse_decisions() {
        assert_eq!(reading(SCALE / 16, SCALE / 4, 256, true), 16);
        assert_eq!(reading(SCALE / 16, SCALE / 16, 256, false), 5);
        assert_eq!(reading(SCALE / 16, SCALE / 16, 256, true), 5);
        let t = inverse_trace(4, 4092, false);
        assert_eq!(t[1], 379 * SCALE);
        assert_eq!(t[2], 809 * SCALE);
        assert_eq!(t[49], 767 * (SCALE / 4096) * 4092);
    }

    #[test]
    fn interior_correction() {
        assert_eq!(upper(&[0, 4, 4, 8, 8], 12), [0, 48, 72, 96, 96]);
        assert_eq!(upper(&[2, -6, 1], 2), [4, 3, 2]);
        assert_eq!(upper(&[2, 1, 0], 2), [4, 2, 0]);
    }

    #[test]
    fn first_input() {
        assert_eq!(start(4, 0)[2], [0, 256, 256, 512, 512]);
        assert_eq!(start(4, 1)[1][1], 80);
        assert_eq!(start(4, -1)[1][1], 48);
    }

    #[test]
    fn two_scales() {
        assert_eq!(contacts(4, 1), "contact 4 1 1/4 0/1 1/64");
        assert!(contacts(4, 2).ends_with(" 1/128 3/160"));
        assert!(contacts(2, 2).ends_with(" 1/16 1/7"));
    }
}
