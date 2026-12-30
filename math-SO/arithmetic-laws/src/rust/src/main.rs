//! Integer controls and single-instance commands for Splitting and Observation.
mod area;
mod arity;
mod boards;
mod compressed;
mod examples;
mod queries;
mod seven;
mod spectrum;

use std::{env, process::ExitCode};

fn evaluate(args: &[&str]) -> Result<String, &'static str> {
    const RANGE: &str = "Expected integers in the documented domain";
    let read = |s: &str| {
        s.parse::<i64>()
            .ok()
            .filter(|v| (-256..=256).contains(v))
            .ok_or(RANGE)
    };
    match args {
        ["levels" | "tables"] => Ok(compressed::run(args[0])),
        ["rules" | "marked"] => Ok(arity::run(args[0])),
        ["lifts"] => Ok(seven::run()),
        ["spectrum" | "commutators" | "inclusion" | "collisions"] => Ok(spectrum::run(args[0])),
        ["grid"] => Ok(examples::grid()),
        ["laws"] => Ok(examples::laws()),
        ["squares"] => Ok(examples::squares()),
        ["decisions"] => Ok(queries::run(None)),
        ["indices"] => Ok(area::census()),
        ["five"] => Ok(boards::five().details([0, -1, 3, 0])),
        ["--lift" | "--inspect", m, a, b, c, d] => {
            let (m, a, b, c, d) = (read(m)?, read(a)?, read(b)?, read(c)?, read(d)?);
            if !(0..=48).contains(&m) {
                return Err(RANGE);
            }
            if (m == 0 && c != 0) || (m > 0 && c % m != 0) {
                return Err("The action does not preserve the mark");
            }
            let op = [a, b, c, d];
            if args[0] == "--lift" {
                return Ok(boards::ladder(m as usize).details(op));
            }
            if 4 * (a * d - b * c) <= (a + d).pow(2) {
                return Err("The index search needs positive Delta");
            }
            Ok(area::inspect(m, op))
        }
        ["--choose", m, t, n] => {
            let (m, t, n) = (read(m)?, read(t)?, read(n)?);
            if !(0..=48).contains(&m) || t * t >= 4 * n {
                return Err(RANGE);
            }
            match area::roots(m, t, n).first() {
                None => Ok(String::from("No admissible action\n")),
                Some(&r) => {
                    Ok(boards::ladder(m as usize).details([r, -1, r * r - t * r + n, t - r]))
                }
            }
        }
        ["--cost", m, t, n, h] => {
            let (m, t, n, h) = (read(m)?, read(t)?, read(n)?, read(h)?);
            if !(1..=48).contains(&m) || !(1..=16).contains(&h) || t * t >= 4 * n {
                return Err(RANGE);
            }
            if area::roots(m, t, n).is_empty() {
                return Err("Empty promise");
            }
            Ok(queries::run(Some([m, t, n, h])))
        }
        _ => Err(
            "Choose a table, --choose M T N, --lift M A B C D, --inspect M A B C D or --cost M T N H",
        ),
    }
}

fn main() -> ExitCode {
    let words = env::args().skip(1).collect::<Vec<_>>();
    match evaluate(&words.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(s) => {
            print!("{s}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}

#[test]
fn domain() {
    assert!(evaluate(&["--lift", "3", "0", "-1", "1", "0"]).is_err());
    assert!(evaluate(&["--cost", "0", "0", "9", "3"]).is_err());
    assert!(evaluate(&["--inspect", "0", "0", "0", "0", "0"]).is_err());
    assert_eq!(
        evaluate(&["--choose", "3", "0", "1"]).unwrap(),
        "No admissible action\n"
    );
}
