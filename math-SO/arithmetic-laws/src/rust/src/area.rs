//! Minimum of the evaluation index, by exact descent of the form.
use super::boards::{self, Op};
use std::fmt::Write;

pub fn minimum(mut a: i64, mut b: i64, mut c: i64) -> i64 {
    assert!(a > 0 && 4 * a * c > b * b);
    let limit = a;
    for _ in 0..limit {
        let k = (a + b).div_euclid(2 * a);
        (b, c) = (b - 2 * k * a, c - k * b + k * k * a);
        assert!(b.abs() <= a && c > 0);
        if c >= a {
            return a;
        }
        (a, c) = (c, a);
    }
    unreachable!("positive leading coefficient decreased too many times")
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

pub fn roots(m: i64, t: i64, n: i64) -> Vec<i64> {
    (0..m).filter(|&i| (i * i - t * i + n) % m == 0).collect()
}

pub fn form([a, b, c, d]: Op) -> [i64; 6] {
    let delta = 4 * (a * d - b * c) - (a + d).pow(2);
    assert!(delta > 0);
    let (p, q, r) = (c.abs(), c.signum() * (d - a), b.abs());
    let best = minimum(p, q, r);
    let start = p.min(r);
    let (x, y) = (
        (4 * r * start / delta).isqrt(),
        (4 * p * start / delta).isqrt(),
    );
    let content = gcd(p, gcd(q, r));
    assert_eq!(best % content, 0);
    [delta, content, x, y, best, r]
}

pub fn census() -> String {
    let mut out = String::from(
        "line,m,delta,t,n,a,b,c,d,roots,content,X,Y,minimum,at_e,new_a,new_b,new_c,new_d,new_at_e,offset,least,new_offset,new_least\n",
    );
    let mut line = 1;
    let mut accepted = 0;
    let mut all_roots = 0;
    let mut units = 0;
    for m in 0..=48 {
        let table = boards::archive(m);
        for delta in (3..=256).filter(|d| d % 4 == 3 || d % 4 == 0) {
            line += 1;
            let t = delta % 2;
            let n = (delta + t) / 4;
            let list = roots(m, t, n);
            let Some(&a) = list.first() else { continue };
            accepted += 1;
            let d = t - a;
            let c = n - a * d;
            let b = -c / m;
            let recorded = [a, b, m, d];
            let [spread, g, x, y, best, e] = form(recorded);
            assert_eq!(spread, delta);
            if best == 1 {
                units += 1;
            }
            let (k, v) = table.summary(recorded);
            let (l, w) = table.summary([a, -1, c, d]);
            for &r in &list {
                let f = n - r * (t - r);
                assert_eq!(f % m, 0);
                assert_eq!(r * (t - r) + f, n);
                let [s, _, _, _, minimum, at_e] = form([r, -1, f, t - r]);
                assert_eq!([s, minimum, at_e], [delta, 1, 1]);
                all_roots += 1;
            }
            writeln!(out,"{line},{m},{delta},{t},{n},{a},{b},{m},{d},{},{g},{x},{y},{best},{e},{a},-1,{c},{d},1,{k},{v},{l},{w}",list.len()).unwrap();
        }
    }
    assert_eq!((line, accepted, all_roots, units), (6273, 2619, 5951, 664));
    out
}

pub fn inspect(m: i64, [a, b, c, d]: Op) -> String {
    let [delta, g, x, y, best, e] = form([a, b, c, d]);
    format!(
        "m,a,b,c,d,delta,content,X,Y,minimum,at_e\n{m},{a},{b},{c},{d},{delta},{g},{x},{y},{best},{e}\n"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn change_direction() {
        for op in [[-9, -2, 45, 9], [9, 2, -45, -9]] {
            assert_eq!(form(op)[4], 2);
        }
        assert_eq!(minimum(3, -2, 2), 2);
        assert_eq!(minimum(28, -37, 13), 4);
    }
}
