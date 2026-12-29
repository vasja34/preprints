//! Six integral witnesses in doubled units. Reconstruct by rectangle indicators.
use copula_intervals_controls::{Grid, survivors};

// a,b are the two rows, c,d the columns. e is the edge number in the figure.
// The last bit reverses the diagonal. Indices start at one.
const RECT: [[usize; 6]; 27] = [
    [7, 8, 1, 52, 1, 0],
    [6, 9, 5, 51, 2, 0],
    [5, 10, 38, 50, 9, 0],
    [15, 16, 6, 37, 2, 0],
    [14, 17, 27, 36, 7, 0],
    [13, 18, 31, 35, 8, 0],
    [22, 23, 32, 45, 8, 0],
    [21, 24, 39, 44, 9, 0],
    [30, 31, 2, 24, 1, 0],
    [29, 32, 9, 23, 3, 0],
    [37, 38, 13, 26, 4, 0],
    [36, 39, 17, 25, 5, 0],
    [42, 43, 18, 47, 5, 0],
    [41, 44, 28, 46, 7, 0],
    [49, 50, 10, 54, 3, 0],
    [48, 51, 14, 53, 4, 0],
    [1, 33, 3, 4, 1, 1],
    [2, 19, 7, 8, 2, 1],
    [27, 52, 11, 12, 3, 1],
    [34, 53, 15, 16, 4, 1],
    [35, 45, 19, 20, 5, 1],
    [28, 40, 21, 22, 6, 0],
    [11, 46, 29, 30, 7, 1],
    [12, 25, 33, 34, 8, 1],
    [3, 26, 40, 41, 9, 1],
    [20, 47, 42, 43, 10, 0],
    [4, 54, 48, 49, 11, 0],
];
const WITNESSES: [&[u8; 11]; 6] = [
    b"00000211012",
    b"00110120200",
    b"01202001100",
    b"02110100020",
    b"10102002001",
    b"20020011010",
];

fn read(i: usize, j: usize, w: &[u8; 11]) -> u16 {
    let mut sum = 0;
    for [a, b, c, d, e, rev] in RECT {
        if i < a || j < c {
            continue;
        }
        sum += match (i >= b, j >= d) {
            (true, true) => 4,
            (true, false) | (false, true) => 2,
            (false, false) => {
                let x = u16::from(w[e - 1] - b'0');
                if rev == 1 { 2 - x } else { x }
            }
        }
    }
    sum
}

fn main() {
    let mut lo: Grid = vec![vec![0; 55]; 55];
    let mut hi = lo.clone();
    for i in 0..=54 {
        for j in 0..=54 {
            let arr = WITNESSES.map(|w| read(i, j, w));
            let (a, b) = (*arr.iter().min().unwrap(), *arr.iter().max().unwrap());
            assert!(a % 2 == 0 && b % 2 == 0 && b - a <= 2);
            lo[i][j] = a / 2;
            hi[i][j] = b / 2;
        }
    }
    let mask = survivors(&lo, &hi);
    eprintln!("Reachable column sets {mask:?}");
    assert_eq!(mask.last(), Some(&0));
    for grid in [lo, hi] {
        for row in grid {
            println!(
                "{}",
                row.iter().map(u16::to_string).collect::<Vec<_>>().join(" ")
            );
        }
    }
}
