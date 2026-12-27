//! Batch protocol for reproducible comparisons. See the adjacent reader guide.
use smith_entropy_controls::{lattice, profiles};
use std::io::{self, BufRead};

fn parse<T: std::str::FromStr>(s: &str) -> Result<T, &'static str> {
    s.parse().map_err(|_| "invalid number")
}
fn fields<T: std::str::FromStr>(s: &str) -> Result<Vec<T>, &'static str> {
    if s == "-" {
        return Ok(Vec::new());
    }
    s.split(',').map(parse).collect()
}
fn process(s: &str) -> Result<(), &'static str> {
    let t: Vec<_> = s.split_whitespace().collect();
    match t.as_slice() {
        ["J", id, p, q, d, rows, cols @ ..] => {
            let data = cols
                .iter()
                .map(|s| fields(s))
                .collect::<Result<Vec<_>, _>>()?;
            let jumps = lattice::jumps(parse(p)?, parse(q)?, &fields(d)?, rows, &data)?;
            let trace = jumps
                .into_iter()
                .map(|st| format!("{}:{}", st.index, st.gain))
                .collect::<Vec<_>>()
                .join(",");
            println!("J {id} |{trace}");
        }
        ["F", id, m, cap, widths] => {
            let arr = profiles::fill(parse(m)?, &fields(widths)?, parse(cap)?)?;
            let text = arr.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
            println!("F {id} |{text}");
        }
        ["E", id, d, b, r] => {
            let (d, b, r) = (parse(d)?, parse(b)?, parse(r)?);
            if d == 0 || b < d || r <= 1 {
                return Err("invalid multiplier");
            }
            let (j, x) = profiles::extra(d, b, r);
            println!("E {id} |{j},{x}");
        }
        ["P", b, r] => {
            let (b, r) = (parse(b)?, parse(r)?);
            if !(1..=256).contains(&b) || !(1..=3).contains(&r) {
                return Err("table range");
            }
            for line in profiles::table(b, r) {
                println!("{line}");
            }
        }
        _ => return Err("invalid record"),
    }
    Ok(())
}

fn main() {
    for (i, line) in io::stdin().lock().lines().enumerate() {
        if let Err(e) = line.map_err(|_| "input error").and_then(|s| process(&s)) {
            eprintln!("Line {} rejected, {e}", i + 1);
            std::process::exit(2);
        }
    }
}
