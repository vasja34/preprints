//! Finite controls for the common detector argument.
use std::{collections::BTreeSet, env};
type Quad = [usize; 4];

fn encode(m: usize, places: Quad, marks: usize) -> usize {
    let width = (m - 1) / 2;
    let mut code = 0;
    for (row, t) in places.into_iter().enumerate() {
        for gap in 1..=width {
            let first = marks >> ((t + gap) % m);
            let other = marks >> ((t + m - gap) % m);
            code |= ((first ^ other) & 1) << (width * row + gap - 1);
        }
    }
    code
}

struct Choices {
    size: usize,
    // For the first three rows keep the set of allowed fourth rows.
    full: Vec<u64>,
    // One list per pair of the first three rows.
    inside: [Vec<bool>; 3],
    outside: [Vec<u64>; 3],
    last: [Vec<u64>; 3],
}

impl Choices {
    fn new(size: usize) -> Self {
        Self {
            size,
            full: vec![0; size.pow(3)],
            inside: std::array::from_fn(|_| vec![false; size * size]),
            outside: std::array::from_fn(|_| vec![0; size * size]),
            last: std::array::from_fn(|_| vec![0; size]),
        }
    }

    fn prefix(&self, code: usize) -> [usize; 3] {
        [
            code % self.size,
            code / self.size % self.size,
            code / self.size.pow(2) % self.size,
        ]
    }

    fn pairs(&self, rows: [usize; 3]) -> [usize; 3] {
        let [x, y, z] = rows;
        [x + self.size * y, x + self.size * z, y + self.size * z]
    }

    fn add(&mut self, code: usize) {
        let bit = 1u64 << (code / self.full.len());
        let rows = self.prefix(code);
        let pairs = self.pairs(rows);
        self.full[code % self.size.pow(3)] |= bit;
        for j in 0..3 {
            self.inside[j][pairs[j]] = true;
            self.outside[j][pairs[j]] |= bit;
            self.last[j][rows[j]] |= bit;
        }
    }

    fn counts(&self) -> ([u64; 6], Option<usize>) {
        let mut total = [0u64; 6];
        let mut rival = None;
        for (code, &possible) in self.full.iter().enumerate() {
            let rows = self.prefix(code);
            let pairs = self.pairs(rows);
            if !(0..3).all(|j| self.inside[j][pairs[j]]) {
                continue;
            }
            let pair_ok = (0..3).fold(u64::MAX, |w, j| w & self.last[j][rows[j]]);
            let [xy, xz, yz] = std::array::from_fn(|j| self.outside[j][pairs[j]]);
            let base = if possible != 0 { u64::MAX } else { 0 };
            let through_last = xy & xz & yz;
            let unions = [
                pair_ok,
                base & xy & xz,
                base & xy & yz,
                base & xz & yz,
                through_last,
                base & through_last,
            ];
            for (j, mask) in unions.into_iter().enumerate() {
                assert_eq!(mask & possible, possible);
                total[j] += u64::from(mask.count_ones());
            }
            let missing = pair_ok & !possible;
            if missing != 0 {
                let v = code + self.full.len() * missing.trailing_zeros() as usize;
                if rival.is_none_or(|current| v < current) {
                    rival = Some(v);
                }
            }
        }
        (total, rival)
    }
}

fn check(m: usize, places: Quad) {
    let mut choices = Choices::new(1 << ((m - 1) / 2));
    let mut records = BTreeSet::new();
    let witness = (1 << m) / 3;
    for marks in 0..(1 << m) {
        let code = encode(m, places, marks);
        if records.insert(code) {
            choices.add(code);
        }
    }
    let (local, missing) = choices.counts();
    let [pairs, a, b, c, d, all] = local;
    let n = records.len();
    let mut counts = vec![0usize; choices.full.len() * choices.size];
    for marks in 0..(1 << m) {
        counts[encode(m, places, marks)] += 1;
    }
    let fibre = (1 << m) / n;
    assert!(records.iter().all(|&code| counts[code] == fibre));
    assert!(local[1..].iter().all(|&x| x == n as u64));
    let [u, v, w, t] = places;
    let rival = missing.map_or_else(|| "-".to_string(), |x| x.to_string());
    let result = encode(m, places, witness);
    println!(
        "{m},{u},{v},{w},{t},{n},{fibre},{pairs},{a},{b},{c},{d},{all},{rival},{witness},{result}"
    );
}

fn panels() {
    println!(
        "period,u,v,w,t,global,readers,pairs,anchor_u,anchor_v,anchor_w,anchor_t,triples,rival,marks,record"
    );
    for m in 4..=12 {
        for a in 1..m {
            for b in a + 1..m {
                for c in b + 1..m {
                    check(m, [0, a, b, c]);
                }
            }
        }
    }
}

fn settings(h: i32) -> Vec<i32> {
    if h == 1 {
        return vec![0, 1, 3, 2];
    }
    let mut places = Vec::new();
    for j in 0..h {
        let a = 2 * h * j;
        places.push(a);
        places.push(if j == h - 1 { a - h + 1 } else { a + 1 });
    }
    places
}
fn cuts() {
    println!("h,slot,setting,start,end,input,bit,omit_marks");
    for h in 1..=20 {
        let places = settings(h);
        let n = places.len();
        let mut objects = vec![if h == 1 { 5 } else { 8 * h * h + 1 }];
        for (i, t) in places.iter().enumerate() {
            objects.push(2 * t - objects[i]);
        }
        assert_eq!(objects[0], objects[n]);
        assert_eq!(objects.iter().collect::<BTreeSet<_>>().len(), n);
        assert_eq!(places.iter().collect::<BTreeSet<_>>().len(), n);
        for (i, t) in places.iter().enumerate() {
            let mut marks = vec![false; n];
            for k in 1..n {
                let p = (i + k) % n;
                marks[(p + 1) % n] = marks[p] ^ (p == 0);
            }
            let word: String = marks
                .into_iter()
                .map(|x| if x { '1' } else { '0' })
                .collect();
            let a = objects[i];
            let b = objects[i + 1];
            let gap = (a - t).abs();
            let bit = u8::from(i == 0);
            println!("{h},{i},{t},{a},{b},{gap},{bit},{word}");
        }
    }
}
fn main() {
    match env::args().nth(1).as_deref() {
        Some("glue") => panels(),
        Some("rowcuts") => cuts(),
        _ => {
            eprintln!("Choose glue or rowcuts");
            std::process::exit(2);
        }
    }
}
