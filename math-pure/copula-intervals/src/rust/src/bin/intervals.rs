//! Independent enumeration for the order-seven obstruction. No crates.
type Matrix = [[i8; 8]; 8];

fn candidates(n: usize) -> Vec<Matrix> {
    // Each column's running sum is a bit. The next row must alternate signs.
    fn dfs(n: usize, r: usize, state: u32, h: &mut Matrix, out: &mut Vec<Matrix>) {
        if r > n {
            out.push(*h);
            return;
        }
        for next in 0_u32..1 << n {
            if next.count_ones() as usize != r {
                continue;
            }
            let mut valid = true;
            let previous = h[r - 1];
            for (j, cell) in h[r].iter_mut().enumerate().take(n + 1).skip(1) {
                let set = (1 << j) - 1;
                let prefix = (next & set).count_ones() as i8;
                if !(0..=1).contains(&(prefix - previous[j])) {
                    valid = false;
                    break;
                }
                *cell = prefix;
            }
            if valid {
                dfs(n, r + 1, next, h, out);
            }
        }
        assert_eq!(state.count_ones() as usize, r - 1);
    }
    let mut out = vec![];
    dfs(n, 1, 0, &mut [[0; 8]; 8], &mut out);
    out
}

fn ic(n: usize, p: &Matrix, q: &Matrix) -> bool {
    for i in 0..n {
        for j in i + 1..=n {
            for k in 0..n {
                for l in k + 1..=n {
                    if q[i][k] + p[j][l] < p[i][l] + p[j][k]
                        || p[i][k] + q[j][l] < p[i][l] + p[j][k]
                        || q[i][k] + q[j][l] < q[i][l] + p[j][k]
                        || q[i][k] + q[j][l] < p[i][l] + q[j][k]
                    {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn intervals(n: usize) -> [usize; 4] {
    assert!((1..=6).contains(&n));
    let arrays = candidates(n);
    let mut free = [0u64; 6];
    for (j, mask) in free.iter_mut().enumerate().take(n) {
        for s in 0..1 << n {
            if s & (1 << j) == 0 {
                *mask |= 1u64 << s;
            }
        }
    }
    let allowed: Vec<_> = arrays
        .iter()
        .map(|h| {
            let (mut low, mut high) = ([0u64; 7], [0u64; 7]);
            for s in 1_u64..1 << n {
                let r = s.count_ones() as usize;
                let value = |k: usize| (s & ((1u64 << k) - 1u64)).count_ones() as i8;
                if (1..n).all(|k| value(k) >= h[r][k]) {
                    low[r] |= 1 << s;
                }
                if (1..n).all(|k| value(k) <= h[r][k]) {
                    high[r] |= 1 << s;
                }
            }
            (low, high)
        })
        .collect();
    let mut counts = [arrays.len(), 0, 0, 0];
    for (i, p) in arrays.iter().enumerate() {
        'q: for (j, q) in arrays.iter().enumerate() {
            for a in 1..n {
                for b in 1..n {
                    if !(0..=1).contains(&(q[a][b] - p[a][b])) {
                        continue 'q;
                    }
                }
            }
            counts[1] += 1;
            // Bit s records reachability of a permutation prefix using the set s.
            let mut reach = 1u64;
            for r in 1..=n {
                let mut new = 0;
                for (col, &mask) in free.iter().enumerate().take(n) {
                    new |= (reach & mask) << (1 << col);
                }
                reach = new & allowed[i].0[r] & allowed[j].1[r];
                if reach == 0 {
                    break;
                }
            }
            if reach == 0 {
                counts[2] += 1;
                if ic(n, p, q) {
                    counts[3] += 1;
                }
            }
        }
    }
    counts
}

fn from_perm(rows: &[usize; 7]) -> Matrix {
    let mut p = [[0; 8]; 8];
    for i in 1..8 {
        let previous = p[i - 1];
        for (j, cell) in p[i].iter_mut().enumerate().skip(1) {
            *cell = previous[j] + (rows[i - 1] <= j) as i8;
        }
    }
    p
}

fn order_seven() {
    let a = from_perm(&[4, 1, 3, 7, 5, 2, 6]);
    let b = from_perm(&[2, 5, 6, 1, 3, 7, 4]);
    let (mut p, mut q) = ([[0; 8]; 8], [[0; 8]; 8]);
    for i in 0..8 {
        for j in 0..8 {
            p[i][j] = (a[i][j] + b[i][j]) / 2;
            q[i][j] = (a[i][j] + b[i][j] + 1) / 2;
        }
    }
    assert!(ic(7, &p, &q));
    fn every(rows: &mut [usize; 7], i: usize, p: &Matrix, q: &Matrix) -> usize {
        if i == 7 {
            let t = from_perm(rows);
            assert!((1..7).any(|x| (1..7).any(|y| t[x][y] < p[x][y] || t[x][y] > q[x][y])));
            return 1;
        }
        let mut count = 0;
        for j in i..7 {
            rows.swap(i, j);
            count += every(rows, i + 1, p, q);
            rows.swap(i, j);
        }
        count
    }
    assert_eq!(every(&mut [1, 2, 3, 4, 5, 6, 7], 0, &p, &q), 5040);
    let u =
        |h: Matrix| h[1][1] - h[1][4] - h[2][2] + h[2][3] + h[3][2] + h[3][4] - h[4][1] + h[4][3];
    let l =
        |h: Matrix| h[3][4] + h[3][6] + h[4][3] - h[4][5] - h[5][4] + h[5][5] + h[6][3] - h[6][6];
    assert_eq!((u(p), u(q), l(p), l(q), a[3][3] + b[3][3]), (3, 3, 3, 3, 3));
}

fn main() {
    let expected = [
        [1, 1, 0, 0],
        [2, 3, 0, 0],
        [7, 26, 1, 0],
        [42, 628, 70, 0],
        [429, 41784, 9076, 0],
        [7436, 7517457, 2605042, 0],
    ];
    println!("order\tarrays\twidth_at_most_one\tno_permutation\tno_permutation_and_ic2");
    for n in 1..=6 {
        let z = intervals(n);
        assert_eq!(z, expected[n - 1]);
        println!("{}\t{}\t{}\t{}\t{}", n, z[0], z[1], z[2], z[3]);
    }
    order_seven();
    println!("Order seven: all 5040 permutations excluded. IC2 and exact numerator checked.");
}
