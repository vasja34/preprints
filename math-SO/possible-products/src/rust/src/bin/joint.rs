//! Finite controls. The input coordinates are used only in this audit.
use std::collections::{BTreeSet, VecDeque};
fn gcd(mut a: i32, mut b: i32) -> i32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
struct Panel {
    a: i32,
    b: i32,
    g: i32,
    r: i32,
    p: i32,
}
impl Panel {
    fn step(&self, u: i32, x: i32) -> (i32, bool) {
        let y = 2 * u - x;
        let first = if self.r == 2 { self.a } else { 0 };
        let changed = if self.g == 1 {
            u == first && (x == self.p || y == self.p)
        } else {
            x % self.g != 0 && u == if self.r % 2 == 1 { self.a } else { self.b }
        };
        assert!(x != y || !changed);
        (y, changed)
    }
    fn shortest(&self, limit: i32) -> i32 {
        let mut queue = VecDeque::from([(self.p, false, 0)]);
        let mut seen = BTreeSet::from([(self.p, false)]);
        while let Some((x, mark, length)) = queue.pop_front() {
            if x == self.p && mark {
                return length;
            }
            if length >= limit {
                continue;
            }
            for u in [0, self.a, self.b] {
                let (y, change) = self.step(u, x);
                if seen.insert((y, mark ^ change)) {
                    queue.push_back((y, mark ^ change, length + 1));
                }
            }
        }
        panic!("no changed return in promised bound");
    }
    fn verify(&self, word: &str) {
        let mut seen = BTreeSet::new();
        let (mut x, mut odd) = (self.p, false);
        for c in word.bytes() {
            assert!(seen.insert(x));
            let u = match c {
                b'C' => 0,
                b'V' => self.a,
                b'W' => self.b,
                _ => unreachable!(),
            };
            let (y, change) = self.step(u, x);
            odd ^= change;
            x = y;
        }
        assert_eq!((x, odd), (self.p, true));
    }
}
fn run(a: i32, b: i32) {
    let g = gcd(a, b);
    let (r, s) = (b / g, a / g);
    let p = if g > 1 { 1 } else { 20 * b + 1 };
    let w = if r == 2 {
        4
    } else if g == 1 {
        6
    } else {
        2 * r
    };
    let word = if g > 1 {
        "WV".repeat(s as usize) + &"CV".repeat((r - s) as usize)
    } else if r == 2 {
        "VCVW".into()
    } else {
        "CVWCVW".into()
    };
    let dev = Panel { a, b, g, r, p };
    dev.verify(&word);
    let found = dev.shortest(w);
    assert_eq!(found, w);
    println!("{a},{b},{g},{r},{s},{p},{word},{w},{found}");
}
fn ladder(n: usize, omissions: bool) {
    let mut path = Vec::new();
    for (j, i) in (0..=n).chain((0..=n).rev()).enumerate() {
        let p = 4 + 2 * (i as i32);
        path.push(if j % 2 == 0 { p } else { 2 - p });
    }
    path.rotate_right(1);
    let m = path.len();
    for i in 0..m {
        let (x, y) = (path[i], path[(i + 1) % m]);
        assert_eq!((x + y) % 2, 0);
        let setting = (x + y) / 2;
        assert!((0..=2).contains(&setting));
        if omissions {
            let mut reader = vec![b'0'; m];
            for t in 1..m {
                let z = (i + t) % m;
                reader[(z + 1) % m] = reader[z] ^ u8::from(z == 0);
            }
            assert_ne!(reader[i] ^ reader[(i + 1) % m], u8::from(i == 0));
            println!("{n},{i},{}", String::from_utf8(reader).unwrap());
        } else {
            println!(
                "{n},{i},{x},{y},{setting},{},{}",
                (x - setting).abs(),
                u8::from(i == 0)
            );
        }
    }
}
fn main() {
    let mode = std::env::args()
        .nth(1)
        .expect("returns, ladders or omissions");
    if mode == "returns" {
        println!("a,b,block,r,s,start,route,width,shortest");
        for b in 2..=12 {
            for a in 1..b {
                run(a, b);
            }
        }
        for n in 7..=24 {
            run(2, 2 * n);
        }
    } else {
        assert!(mode == "omissions" || mode == "ladders");
        if mode == "ladders" {
            println!("n,slot,from_object,to_object,setting,input,bit");
        } else {
            println!("n,slot,marks");
        }
        for n in 1..=18 {
            ladder(n, mode == "omissions");
        }
    }
}
