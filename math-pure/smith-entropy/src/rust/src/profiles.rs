//! Grow valid profiles one prime-power address at a time.
//! The caller compares these records against an invariant-factor enumeration.
use std::collections::BTreeMap;

type Cell = (u64, usize);
type Profile = BTreeMap<Cell, u32>;

fn primes(b: u64) -> Vec<u64> {
    let mut allowed = vec![true; b as usize + 1];
    let mut out = Vec::new();
    for p in 2..=b {
        if allowed[p as usize] {
            out.push(p);
            for m in (p * p..=b).step_by(p as usize) {
                allowed[m as usize] = false;
            }
        }
    }
    out
}

fn grid(b: u64) -> Vec<Cell> {
    let mut out = Vec::new();
    for p in primes(b) {
        let mut power = p;
        let mut k = 1;
        while power <= b {
            out.push((p, k));
            power *= p;
            k += 1;
        }
    }
    out
}

fn divisor(q: Cell) -> u64 {
    q.0.pow(q.1 as u32)
}

fn read(x: &Profile, key: Cell) -> u32 {
    *x.get(&key).unwrap_or(&0)
}

fn factors(x: &Profile, r: u32) -> Vec<u64> {
    let mut out = vec![1; r as usize];
    for (&(p, _), &d) in x {
        for a in out.iter_mut().take(d as usize) {
            *a *= p;
        }
    }
    out
}

// The order is available only after proposing a completion.
fn certificate(b: u64, r: u32, x: &Profile, list: &[Cell]) -> Vec<u64> {
    let d: u64 = factors(x, r).iter().product();
    list.iter()
        .copied()
        .filter(|&(p, k)| {
            let h = read(x, (p, k));
            let prev = if k == 1 { r } else { read(x, (p, k - 1)) };
            h > read(x, (p, k + 1)) || (prev > h && p * d <= b)
        })
        .map(divisor)
        .collect()
}

// This strategy can inspect the hidden input only via the answer function.
fn recover(b: u64, answer: impl Fn(Cell) -> u32) -> (Profile, Vec<u64>) {
    let mut guessed = Profile::new();
    let mut trace = Vec::new();
    let mut budget = b;
    for p in primes(b) {
        if p > budget {
            break;
        }
        let mut k = 1;
        while p <= budget {
            let d = answer((p, k));
            trace.push(divisor((p, k)));
            if d == 0 {
                break;
            }
            guessed.insert((p, k), d);
            budget /= p.pow(d);
            k += 1;
        }
    }
    (guessed, trace)
}

fn visit(cells: &[Cell], rem: u64, r: u32, x: &mut Profile, emit: &mut impl FnMut(&Profile)) {
    let Some((&cell, rest)) = cells.split_first() else {
        emit(x);
        return;
    };
    let (p, k) = cell;
    let limit = if k == 1 { r } else { read(x, (p, k - 1)) };
    visit(rest, rem, r, x, emit);
    let mut left = rem;
    for h in 1..=limit {
        left /= p;
        if left == 0 {
            break;
        }
        x.insert(cell, h);
        visit(rest, left, r, x, emit);
    }
    x.remove(&cell);
}

fn join(v: &[u64]) -> String {
    v.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
}

pub fn table(b: u64, r: u32) -> Vec<String> {
    assert!((1..=256).contains(&b) && (1..=3).contains(&r));
    let cells = grid(b);
    let mut rows = Vec::new();
    visit(&cells, b, r, &mut Profile::new(), &mut |x| {
        let (y, trace) = recover(b, |cell| read(x, cell));
        assert_eq!(&y, x);
        let forced = certificate(b, r, x, &cells);
        let values: Vec<u64> = cells.iter().map(|&c| read(x, c).into()).collect();
        rows.push(format!(
            "P {b} {r} {} |{}|{}|{}",
            join(&factors(&y, r)),
            join(&values),
            join(&trace),
            join(&forced)
        ));
    });
    rows
}

/// Round prescribed widths first, then extend their support with one cell at a time.
pub fn fill(mut m: u64, rounded: &[u64], width: u64) -> Result<Vec<u64>, &'static str> {
    if width == 0
        || rounded.iter().any(|&v| v > width)
        || rounded.windows(2).any(|z| z[0] < z[1])
        || m > 4096
    {
        return Err("invalid layer shape");
    }
    let mut out = Vec::new();
    for &v in rounded {
        if v == 0 {
            break;
        }
        if v > m {
            return Err("overdrawn length");
        }
        out.push(v);
        m -= v;
    }
    out.extend(std::iter::repeat_n(1, m as usize));
    Ok(out)
}

pub fn extra(original: u128, cap: u128, prime: u128) -> (usize, u128) {
    assert!(0 < original && original <= cap && prime > 1);
    let mut order = original;
    let mut count = 0;
    while order <= cap / prime {
        order *= prime;
        count += 1;
    }
    (count, order)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn corners_and_distinct_costs() {
        let x = Profile::from([((2, 1), 1), ((2, 2), 1), ((2, 3), 1), ((2, 4), 1)]);
        assert_eq!(certificate(16, 1, &x, &grid(16)), [16]);
        assert_eq!(grid(16).len(), 10);
        assert_eq!(recover(16, |_| 0).1, [2, 3, 5, 7, 11, 13]);
        assert_eq!(
            recover(16, |c| u32::from(12 % divisor(c) == 0)).1,
            [2, 4, 8, 3]
        );
        assert_eq!(table(256, 2).len(), 402);
    }
    #[test]
    fn mixed_loss_and_collision() {
        assert_eq!(extra(256, 65536, 11), (2, 30976));
        assert_eq!(fill(8, &[2, 2], 4).unwrap(), [2, 2, 1, 1, 1, 1]);
        assert!(fill(4, &[2, 2, 1], 2).is_err());
        assert!(fill(5, &[1, 2], 2).is_err());
        assert_eq!(extra(11, 65536, 11), (3, 14641));
        assert_eq!(fill(4, &[1], 1).unwrap(), [1, 1, 1, 1]);
    }
}
