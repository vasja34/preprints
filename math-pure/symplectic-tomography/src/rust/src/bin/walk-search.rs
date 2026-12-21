//! Enumerate vectors directly, independently of the closed formulas in the library.
use std::collections::BTreeSet;
use std::process::ExitCode;

type Vector = [i32; 4];

fn dot(v: Vector, w: Vector) -> i32 {
    v.into_iter().zip(w).map(|(x, y)| x * y).sum()
}

fn area(v: Vector, w: Vector) -> i32 {
    (0..2).map(|i| v[i] * w[i + 2] - v[i + 2] * w[i]).sum()
}

fn add(v: Vector, w: Vector) -> Vector {
    std::array::from_fn(|i| v[i] + w[i])
}

fn square(v: Vector) -> i32 {
    dot(v, v)
}

fn four() {
    let x = [1, 0, 0, 0];
    let y = [0, 1, 0, 0];
    let mut tables = [BTreeSet::new(), BTreeSet::new()];
    let targets = [[1, 1, 2, 3, 6, 9], [1, 1, 2, 3, 3, 6]];
    let (mut total, mut legal) = (0, 0);
    for s in -3..=3 {
        for h in -3..=3 {
            for k in -3..=3 {
                for u in -3..=3 {
                    total += 1;
                    let a = [s, h, 1, 0];
                    let b = [k, u, 0, 1];
                    if area(a, b) != 0 {
                        continue;
                    }
                    legal += 1;
                    assert_eq!(
                        [area(x, y), area(x, a), area(y, b), area(x, b), area(y, a)],
                        [0, 1, 1, 0, 0]
                    );
                    assert_eq!(h, k);
                    let prefix = [x, y, add(x, y), a, b, add(x, b)].map(square);
                    for (table, target) in tables.iter_mut().zip(targets) {
                        if prefix != target {
                            continue;
                        }
                        let walk = add(add(x, y), add(a, b));
                        let mut row = [0; 11];
                        row[..2].copy_from_slice(&[s, u]);
                        row[2..8].copy_from_slice(&prefix);
                        row[8..].copy_from_slice(&[square(walk), square(add(walk, b)), dot(a, b)]);
                        assert!(table.insert(row));
                    }
                }
            }
        }
    }
    assert_eq!((total, legal), (2401, 343));
    println!("s,u,x1,x2,sum_x,y1,y2,x1_y2,once,twice,partner_dot");
    for (i, table) in tables.into_iter().enumerate() {
        assert_eq!(table.len(), 4);
        let distinct = |column: usize| {
            table
                .iter()
                .map(|row| row[column])
                .collect::<BTreeSet<_>>()
                .len()
        };
        assert_eq!((distinct(8), distinct(9)), (4 - i, 4));
        for row in table.iter().rev() {
            println!("{}", row.map(|v| v.to_string()).join(","));
        }
    }
}

fn ties() {
    println!("p,t,twice_left,twice_right,energy");
    for p in -2..=2 {
        for t in -2..=2 {
            // Coordinates are doubled. Prefer zero for a constant energy.
            let energy = |b| square([2 * p + t * b, 2 * t, 0, 0]);
            let center = (-8..=8).min_by_key(|&b| (energy(b), b != 0)).unwrap();
            let (left, right) = (center - 2, center + 2);
            let answer = energy(left);
            assert_eq!(answer, energy(right));
            assert_eq!(answer % 4, 0);
            println!("{p},{t},{left},{right},{}", answer / 4);
        }
    }
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    match (args.next().as_deref(), args.next()) {
        (Some("four"), None) => four(),
        (Some("ties"), None) => ties(),
        _ => {
            eprintln!("usage: walk-search four|ties");
            return ExitCode::from(2);
        }
    }
    ExitCode::SUCCESS
}
