//! Case studies for the hand calculations and experiments.
use crate::boards;
use std::fmt::Write;

pub fn grid() -> String {
    let mut out = String::from("k,h,x,y,tx,ty,tile,minimum,west\n");
    for k in 1..=12 {
        for h in (1..=k).filter(|z| k % z == 0) {
            let p = k / h;
            for x in -4..=4 {
                for y in -4..=4 {
                    if (x, y) == (0, 0) {
                        continue;
                    }
                    let (u, v) = (-h * y, h * p * p * x);
                    let fee = x * v - y * u;
                    assert_eq!((-h * v, h * p * p * u), (-k * k * x, -k * k * y));
                    assert!(fee >= h);
                    let west = v % fee == 0 && y % fee == 0;
                    writeln!(out, "{k},{h},{x},{y},{u},{v},{fee},{h},{}", u8::from(west)).unwrap();
                }
            }
        }
    }
    out
}

pub fn laws() -> String {
    let mut out = String::from("m,p,q,legal,det_plus,offset,least\n");
    for m in 0..=12 {
        let ladder = boards::ladder(m);
        for p in -6..=6 {
            for q in -12..=12 {
                if (m == 0 && q != 0) || (m > 0 && q % m as i64 != 0) {
                    writeln!(out, "{m},{p},{q},0,,,").unwrap();
                    continue;
                }
                let (offset, least) = ladder.summary([p, -1, -q, 0]);
                writeln!(out, "{m},{p},{q},1,{},{offset},{least}", 1 + p - q).unwrap();
            }
        }
    }
    out
}

pub fn squares() -> String {
    let mut out = String::from("delta,first,excess,radius,count,bands\n");
    for d in (3_i64..=256).filter(|z| z % 4 >= 3 || z % 4 == 0) {
        let t = d % 2;
        let n = (d + t) / 4;
        let mut first = 0;
        let mut extra = 0;
        for value in 1..=n {
            let bound = (4 * value / d).isqrt();
            for y in -bound..=bound {
                if y == 0 {
                    continue;
                }
                let q = 4 * value - d * y * y;
                let s = q.isqrt();
                if s * s == q && (s - t * y) % 2 == 0 {
                    extra += 1 + i64::from(s != 0);
                }
            }
            if extra > 0 {
                first = value;
                break;
            }
        }
        assert_eq!(d, 4 * first - i64::from(extra == 4));
        for r in [1_i64, 2, 4, 8, 16, 32] {
            let bands = (4 * r * r / d).isqrt();
            let count: i64 = (-bands..=bands)
                .map(|y| 2 * r + i64::from(t * y % 2 == 0))
                .sum();
            assert_eq!(bands, (count / (2 * r) - 1) / 2);
            writeln!(out, "{d},{first},{extra},{r},{count},{bands}").unwrap();
        }
    }
    out
}
