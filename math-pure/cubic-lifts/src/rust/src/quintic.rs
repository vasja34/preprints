//! Exhaustive five-parameter control. The decoder is passed only the
//! omitted-slot differences on the five labelled rows, at modulus 121.

const P: usize = 11;
const Q: usize = P * P;
const ROWS: [(usize, usize); 5] = [(1, 5), (2, 8), (5, 7), (7, 6), (9, 0)];
const WEIGHTS: [[usize; 5]; 5] = [
    [5, 3, 4, 2, 9],
    [8, 3, 2, 0, 9],
    [2, 4, 10, 10, 7],
    [2, 2, 1, 5, 1],
    [6, 10, 5, 5, 7],
];

fn f(x: usize) -> usize {
    x * x % Q * x % Q * x % Q * x + x * x * x + 2 * x + 5
}

fn read(data: &[[i32; P - 1]; 5]) -> (usize, [usize; 5]) {
    let mut digits = [0; 5];
    let mut signature = 0;
    for (r, &(x, t)) in ROWS.iter().enumerate() {
        let row = data[r].iter().copied().chain([0]);
        let largest = row.clone().max().expect("Eleven positions");
        let mut indices = row
            .enumerate()
            .filter_map(|(i, z)| (z == largest).then_some(i));
        let position = indices.next().expect("Attained maximum");
        assert_eq!(indices.next(), None, "Nonunique maximum");
        signature = P * signature + position;
        let y = (9 * x + t + P * position) % Q;
        let residual = (Q + y * y % Q - f(x) % Q) % Q;
        assert!(residual.is_multiple_of(P));
        for (coefficient, weight) in digits.iter_mut().zip(WEIGHTS[r]) {
            *coefficient = (*coefficient + weight * (residual / P)) % P;
        }
    }
    (signature, digits)
}

/// Compare the returned digits with the hidden input for each of the
/// 161,051 lifts and count distinct records of the five maxima.
pub fn quintic() -> usize {
    let mut roots = vec![Vec::new(); Q];
    for y in 0..Q {
        roots[y * y % Q].push(y);
    }
    let mut used = vec![false; P.pow(5)];
    let mut values = [0; P];
    for index in 0..used.len() {
        let mut code = index;
        let digits: [usize; 5] = std::array::from_fn(|_| {
            let v = code % P;
            code /= P;
            v
        });
        for (r, val) in values.iter_mut().enumerate() {
            *val = P * digits.iter().rev().fold(0, |s, d| (s * r + d) % P);
        }
        let mut counts = [0_i32; Q];
        for x in 0..Q {
            for &y in &roots[(f(x) + values[x % P]) % Q] {
                counts[(y + 9 * (Q - x)) % Q] += 1;
            }
        }
        let data =
            ROWS.map(|(_, t)| std::array::from_fn(|i| counts[t + i * P] - counts[t + (P - 1) * P]));
        let (signature, parsed) = read(&data);
        assert_eq!(parsed, digits);
        assert!(!used[signature]);
        used[signature] = true;
    }
    assert!(used.iter().all(|v| *v));
    used.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    #[should_panic(expected = "Nonunique maximum")]
    fn reject_flat_rows() {
        read(&[[0; P - 1]; 5]);
    }
    #[test]
    fn every_quintic() {
        assert_eq!(quintic(), 161051);
    }
}
