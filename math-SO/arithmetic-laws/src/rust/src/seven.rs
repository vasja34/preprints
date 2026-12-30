use std::fmt::Write;
type Out = String;
fn file(_name: &str, header: &str) -> Out {
    format!("{header}\n")
}
const N: usize = 7;
type M = [[i64; N]; N];
fn mul<const A: usize, const B: usize, const C: usize>(
    m: [[i64; B]; A],
    n: [[i64; C]; B],
) -> [[i64; C]; A] {
    std::array::from_fn(|i| std::array::from_fn(|j| (0..B).map(|t| m[i][t] * n[t][j]).sum()))
}
pub fn run() -> String {
    // A B C D X Y Z. X=A+C, Y=B+Z, Z=D+D.
    let children = [[0, 4], [1, 4], [2, 5], [3, 5], [0, 2], [1, 6], [3, 3]];
    let mut p: M = [[0; N]; N];
    for (j, cs) in children.iter().enumerate() {
        for &i in cs {
            p[i][j] += 1;
        }
    }
    for start in 0..N {
        let mut seen = [false; N];
        seen[start] = true;
        for _ in 0..N {
            for (j, cs) in children.iter().enumerate() {
                if seen[j] {
                    for &i in cs {
                        seen[i] = true;
                    }
                }
            }
        }
        assert!(seen.iter().all(|&x| x));
    }
    // u=C-D, v=(C-D)+(A-B). Stationary lifts in F.
    let lift = [[0, 1], [0, -1], [1, 1], [-1, -1], [0, 0], [0, 0], [0, 0]];
    let q = [[-1, 0, 1, 0, 0, 0, 0], [-1, -2, 1, 1, 0, 0, 2]];
    let h = [[2], [2], [2], [2], [2], [2], [1]];
    assert_eq!(mul(q, p), q);
    assert_eq!(mul(p, lift), lift);
    assert_eq!(mul(q, lift), [[1, 0], [0, 1]]);
    assert_eq!(mul(q, h), [[0], [0]]);
    assert_eq!(mul(p, h), h.map(|[z]| [2 * z]));
    let mut f = file(
        "lifts",
        "action,i,j,transition,quotient_u,quotient_v,stationary_u,stationary_v,correction,signed,positive",
    );
    for (action, t) in [
        ("minus", [[0, -1], [1, 0]]),
        ("plus", [[0, 1], [1, 0]]),
        ("nilpotent", [[0, 1], [0, 0]]),
        ("e11", [[1, 0], [0, 0]]),
        ("e12", [[0, 1], [0, 0]]),
        ("e21", [[0, 0], [1, 0]]),
        ("e22", [[0, 0], [0, 1]]),
    ] {
        let a = mul(mul(lift, t), q);
        let pos: M = std::array::from_fn(|i| std::array::from_fn(|j| a[i][j] + 3 * h[i][0]));
        assert_eq!(mul(a, p), mul(p, a));
        assert_eq!(mul(pos, p), mul(p, pos));
        assert_eq!(mul(q, a), mul(t, q));
        assert_eq!(mul(q, pos), mul(t, q));
        assert!(pos.iter().flatten().all(|&z| z > 0));
        let square = mul(mul(q, mul(pos, pos)), lift);
        match action {
            "minus" => assert_eq!(square, [[-1, 0], [0, -1]]),
            "plus" => assert_eq!(square, [[1, 0], [0, 1]]),
            "nilpotent" => assert_eq!(square, [[0, 0], [0, 0]]),
            _ => assert_eq!(square, mul(t, t)),
        }
        for i in 0..N {
            for j in 0..N {
                writeln!(
                    f,
                    "{action},{i},{j},{},{},{},{},{},{},{},{}",
                    p[i][j],
                    q[0][j],
                    q[1][j],
                    lift[i][0],
                    lift[i][1],
                    3 * h[i][0],
                    a[i][j],
                    pos[i][j]
                )
                .unwrap();
            }
        }
    }
    f
}
