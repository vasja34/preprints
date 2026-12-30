//! Exact controls for the second paper on Splitting and Observation.
mod capacity;
mod examples;
mod plans;
mod probe;
mod stages;
use std::{env, process::ExitCode};

fn main() -> ExitCode {
    let words = env::args().skip(1).collect::<Vec<_>>();
    let args = words.iter().map(String::as_str).collect::<Vec<_>>();
    match args.as_slice() {
        ["capacity"] => capacity::audit(),
        ["signed"] => capacity::signed(),
        ["stages"] => stages::run(),
        ["probe" | "menus"] => probe::run(args[0]),
        ["plans"] => plans::run(None),
        ["bags"] => examples::bags(),
        ["ground"] => examples::ground(),
        ["turns"] => examples::turns(),
        ["plan", m, c, k, t] => {
            let a = [m, c, k, t].map(|x| x.parse::<usize>().unwrap_or(usize::MAX));
            if !plans::allowed(a) {
                eprintln!("Expected 2 <= m <= 12, m <= c <= 24, 1 <= k <= 48, 0 <= t <= 7");
                return ExitCode::from(2);
            }
            plans::run(Some(a));
        }
        _ => {
            eprintln!(
                "Use capacity, signed, stages, probe, menus, plans, bags, ground, turns or plan m c k t."
            );
            return ExitCode::from(2);
        }
    }
    ExitCode::SUCCESS
}
