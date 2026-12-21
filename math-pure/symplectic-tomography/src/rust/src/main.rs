//! Write a finite table as UTF-8 CSV on standard output.
use std::env;
use symplectic_walks::{Error, budgets, remaining, ties, transcript};

fn row<const N: usize>(values: [i128; N]) -> String {
    values.map(|x| x.to_string()).join(",")
}

fn main() -> Result<(), Error> {
    let mut args = env::args().skip(1);
    match (args.next().as_deref(), args.next()) {
        (Some("four"), None) => {
            println!("s,u,x1,x2,sum_x,y1,y2,x1_y2,once,twice,partner_dot");
            for size in [2, 1] {
                for s in [1, -1] {
                    for u in [size, -size] {
                        println!("{s},{u},{}", row(transcript(s, u)?));
                    }
                }
            }
        }
        (Some("ties"), None) => {
            println!("p,t,twice_left,twice_right,energy");
            for p in -2..=2 {
                for t in -2..=2 {
                    println!("{p},{t},{}", row(ties(p, t)?));
                }
            }
        }
        (Some("disk"), None) => {
            println!("p5,q5,remaining");
            for p in -4..=4 {
                for q in -4..=4 {
                    println!("{p},{q},{}", remaining(p, q, 5)?);
                }
            }
        }
        (Some("budgets"), None) => {
            println!("g,energy,mixed,original,sums,fixed_lower,fixed_upper");
            for g in 1..=8 {
                println!("{g},{}", row(budgets(g)?));
            }
        }
        _ => {
            eprintln!("Expected one table name from four, ties, disk or budgets");
            return Err(Error::InvalidInput);
        }
    }
    Ok(())
}
