//! Emit exact integer verification rows for independent comparison with Python.
use binomial_predicates_controls::{
    binom_probe_mod, bit_len, boundary_collapse_theorem, factor_baseline, factor_sharp, min_fac,
    sweep_exact, verify_walsh_512,
};

fn main() {
    let summary = sweep_exact(12_000);
    println!(
        "SUMMARY {} {} {} {} {} {} {} {} {}",
        summary.limit,
        summary.safe_probes,
        summary.max_sharp_queries,
        summary.max_baseline_queries,
        summary.total_sharp_queries,
        summary.total_baseline_queries,
        summary.composite_collapses,
        summary.even_composite_collapses,
        summary.odd_composite_collapses
    );

    for &n in &[
        9_u64, 10, 12, 14, 27, 35, 77, 85, 105, 221, 243, 1001, 4096, 8137, 12000,
    ] {
        let p = min_fac(n);
        let sharp = factor_sharp(n);
        let base = factor_baseline(n);
        let bdry = binom_probe_mod(n, 2 * p);
        let collapse = u64::from(boundary_collapse_theorem(n));
        println!(
            "LANDMARK {} {} {} {} {} {} {} {} {}",
            n,
            bit_len(n),
            p,
            sharp.queries,
            sharp.direct_bill,
            base.queries,
            base.direct_bill,
            bdry,
            collapse
        );
    }

    let (primes, checked, count, words, _) = verify_walsh_512();
    println!(
        "WALSH {} {} {} {} {} {}",
        primes[0], primes[1], primes[2], checked, count, words
    );
}
