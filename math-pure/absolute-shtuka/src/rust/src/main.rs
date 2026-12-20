//! Emit deterministic, headered CSV for independent comparison.

use shtuka_finite::{Domain, F4, diagonal_grid};

fn main() -> std::process::ExitCode {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode] if mode == "operations" => {
            println!("a,b,sum,product");
            for a in F4::ALL {
                for b in F4::ALL {
                    println!(
                        "{},{},{},{}",
                        a.code(),
                        b.code(),
                        (a + b).code(),
                        (a * b).code()
                    );
                }
            }
        }
        [mode] if mode == "lines" => {
            println!("slope,a,b,value,twisted,rank,twisted_rank");
            for s in F4::ALL {
                for a in F4::ALL {
                    for b in F4::ALL {
                        let r = [a, b];
                        let u = r.map(F4::twist);
                        println!(
                            "{},{},{},{},{},{},{}",
                            s.code(),
                            a.code(),
                            b.code(),
                            s.evaluate(r).code(),
                            s.evaluate(u).code(),
                            s.row_rank(r),
                            s.row_rank(u)
                        );
                    }
                }
            }
        }
        [mode] if mode == "extension" => {
            println!("code,space,rank0,rank1,restriction,stable");
            for code in 0..256 {
                let m = std::array::from_fn(|i| F4::ALL[(code >> (2 * i)) & 3]);
                for k in -3..=3 {
                    let domain = Domain::from_matrix_code(k).expect("enumerated domain");
                    let (r, t) = (domain.rank(m), domain.rank(m.map(F4::twist)));
                    println!("{code},{k},{r},{t},{},{}", r + t, u8::from(k <= 1));
                }
            }
        }
        [mode] if mode == "grid" => {
            println!("d,e,dimension,components,period");
            for d in 1..=32 {
                for e in 1..=32 {
                    let g = diagonal_grid(d, e).expect("positive moduli at most 32");
                    println!("{d},{e},{},{},{}", g.size, g.components, g.period);
                }
            }
        }
        _ => {
            eprintln!("usage: shtuka-finite operations|lines|extension|grid");
            return std::process::ExitCode::from(2);
        }
    }
    std::process::ExitCode::SUCCESS
}
