use emergence_of_constants_controls::{board, lists};
fn main() {
    use std::io::{self, BufRead};
    for line in io::stdin().lock().lines() {
        let v = line
            .expect("read input")
            .split_whitespace()
            .map(str::parse::<i64>)
            .collect::<Result<Vec<_>, _>>()
            .expect("integer fields");
        let [t, u, r, k] = v[..] else {
            panic!("expected t u R k")
        };
        let b = board(t, u, r, k > 0).expect("unsupported board");
        let joint = if k == 0 {
            0
        } else {
            lists(&b.costs, k.try_into().expect("nonnegative k")).expect("count unsupported")
        };
        println!("{} {} {} {}", b.disk, b.square, b.greatest, joint);
    }
}
