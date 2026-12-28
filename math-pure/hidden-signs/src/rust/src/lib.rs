//! Independent integer enumeration of neighbours, disagreements, and width bounds.

fn moves(p: usize) -> [(usize, i32); 4] {
    let (i, j) = (p / 3, p % 3);
    [
        (3 * i + (j + 1) % 3, 1),
        (3 * i + (j + 2) % 3, 1),
        (3 * ((i + 1) % 3) + j, -1),
        (3 * ((i + 2) % 3) + j, -1),
    ]
}
fn trial(bits: u32) -> (i32, i32, i32) {
    let at = |i: usize| if bits & (1 << i) == 0 { 1 } else { -1 };
    let (mut e, mut opt, mut self_score) = (0, 0, 0);
    for p in 0..9 {
        let v: i32 = moves(p).iter().map(|&(q, w)| w * at(q)).sum();
        e += v * v;
        opt += v.abs();
        self_score += v * at(p);
    }
    (e, opt, self_score)
}
fn play(mut x: usize) -> i32 {
    let mut sum = 0;
    while x != 0 {
        sum += (x % 9) / 3;
        x /= 9;
    }
    if sum % 3 == 2 { -1 } else { 1 }
}
fn all_neighbours(x: usize, k: u32, other: usize) -> i32 {
    if k == 0 {
        return play(other);
    }
    moves(x % 9)
        .into_iter()
        .map(|(to, sign)| sign * all_neighbours(x / 9, k - 1, other * 9 + to))
        .sum()
}
fn square_masks() -> Vec<[u8; 4]> {
    let mut out = Vec::new();
    for skip in 0..4 {
        let all = 15 ^ (1_u8 << skip);
        let mut pairs = vec![0, 0, 0];
        for pair in 0_u8..16 {
            if pair.count_ones() == 2 && pair & all == pair {
                pairs.push(pair);
            }
        }
        for second in pairs {
            let third = all ^ second ^ 1;
            assert_eq!(third.count_ones() % 2, 0);
            for (a, b) in [(all, second), (second, all)] {
                out.push(std::array::from_fn(|i| {
                    ((a >> i & 1) << 2) | ((b >> i & 1) << 1) | (third >> i & 1)
                }));
            }
        }
    }
    out
}
fn rational(n: u128, d: u128) -> String {
    let (mut a, mut b) = (n, d);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    format!("{}/{}", n / a, d / a)
}
fn prices(m: u32) -> String {
    let (t, q) = (3_u128.pow(m), 4_u128.pow(m));
    format!(
        "{} {} {}",
        rational(4 * t, 10 * q + 8),
        rational(3 * (t - 1), 2 * (4 * q + t - 1)),
        rational(4 * t, 9 * q)
    )
}
/// Ordered integer records used by the reader checks.
pub fn controls() -> Vec<String> {
    let mut out = Vec::new();
    for bits in 0..512 {
        let (e, reply, same) = trial(bits);
        out.push(format!("board {bits} {e} {reply} {same}"));
    }
    for m in 1..=3 {
        for p in 0..9_usize.pow(m) {
            out.push(format!(
                "move {m} {p} {} {}",
                play(p),
                all_neighbours(p, m, 0)
            ));
        }
    }
    for (j, words) in square_masks().iter().enumerate() {
        for (i, v) in words.iter().enumerate() {
            out.push(format!("square {j} {i} {v}"));
        }
    }
    for mask in 0_u8..16 {
        let mis = mask ^ ((mask >> 1) | ((mask & 1) << 3)) ^ 1;
        out.push(format!("fail {mask} {}", mis.count_ones()));
    }
    for m in 2..=6 {
        for p in 0_u32..(1 << m) {
            for q in 0_u32..(1 << m) {
                if q.count_ones() % 2 == p.count_ones() % 2 {
                    out.push(format!("mask {m} {p} {q}"));
                }
            }
        }
    }
    for m in 2..=46 {
        out.push(format!("width {m} {}", prices(m)));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn board_and_tensor() {
        assert_eq!(trial(0), (0, 0, 0));
        assert_eq!(trial(448), (72, 24, 24));
        for m in 1..=3 {
            let score: i32 = (0..9_usize.pow(m))
                .map(|x| play(x) * all_neighbours(x, m, 0))
                .sum();
            assert_eq!(score, 8 * 27_i32.pow(m) / 9);
        }
    }
    #[test]
    fn opportunities() {
        let draws = square_masks();
        assert_eq!(draws.len(), 48);
        for e in 0..4 {
            for u in 0_u8..8 {
                let count = draws.iter().filter(|s| s[e] == u).count();
                assert_eq!(
                    count,
                    if (u.count_ones() % 2 == 1) == (e == 0) {
                        12
                    } else {
                        0
                    }
                );
            }
        }
    }
    #[test]
    fn interval() {
        assert_eq!(prices(2), "3/14 1/6 1/4");
        assert_eq!(controls().len(), 4312);
    }
}
