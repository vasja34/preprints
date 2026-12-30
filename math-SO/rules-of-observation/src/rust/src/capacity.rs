//! Compare a resource bound on expressions with an unbounded two-resource packing.
pub fn audit() {
    println!("threshold,leaves,depth,syntax_bound,packing_max");
    for m in 2usize..=12 {
        let mut best = [[0; 129]; 41];
        for space in 1..=128 {
            for k in 1..=40 {
                for i in 1..m.min(k) {
                    let block = (i + 1).next_power_of_two();
                    if block <= space {
                        best[k][space] = best[k][space].max(i + best[k - 1 - i][space - block]);
                    }
                }
            }
        }
        let mut current = [0; 41];
        for t in 0..=7 {
            let previous = current;
            for k in 1usize..=40 {
                let mut upper = m.min(k).min(1 << t) - 1;
                if t > 0 {
                    for a in 1..k {
                        upper = upper.max(previous[a] + previous[k - a]);
                    }
                }
                current[k] = upper;
                assert_eq!(best[k][1 << t], upper);
                println!("{m},{k},{t},{upper},{}", best[k][1 << t]);
            }
            if m == 5 && t == 4 {
                assert!(current[15] < 12 && current[16] >= 12);
            }
            if m == 5 && t == 5 {
                assert!(current[15] >= 12);
            }
        }
    }
}
pub fn signed() {
    println!("threshold,level,leaves,depth,rows,positive,off_diagonal");
    for m in 2usize..=8 {
        for c in m..=24 {
            let mut left = c;
            let mut blocks = Vec::new();
            while left > 0 {
                let v = left.min(m - 1);
                blocks.push(v);
                left -= v;
            }
            let cost = c + blocks.len();
            let base = (m + 1).next_power_of_two() / 2;
            let mut high = base - 1;
            let mut depth = base.ilog2();
            while high < c {
                high *= 2;
                depth += 1;
            }
            let mut yes = 0;
            for a in 0..=20 {
                for b in 0..=20 {
                    // Undo consecutive AB insertions until one side is absent.
                    let (mut x, mut y) = (a, b);
                    while x != 0 && y != 0 {
                        x -= 1;
                        y -= 1;
                    }
                    let mut stack = vec![b'C'; c];
                    stack.extend(std::iter::repeat_n(b'A', x));
                    stack.extend(std::iter::repeat_n(b'B', y));
                    let mut ok = true;
                    for &len in &blocks {
                        for _ in 0..len {
                            ok &= stack.pop() == Some(b'C');
                        }
                    }
                    ok &= stack.is_empty();
                    assert_eq!(ok, a == b);
                    yes += usize::from(ok);
                }
            }
            assert_eq!(yes, 21);
            println!("{m},{c},{cost},{depth},441,{yes},0");
        }
    }
}
