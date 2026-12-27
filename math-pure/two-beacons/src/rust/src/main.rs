//! Command-line runner for the zero-dependency `two-beacons-controls` crate.
//!
//! Emits a deterministic JSON summary of all five theorem verification sweeps
//! for bit-for-bit cross-checking against the independent Python reference.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

use two_beacons_controls::{
    run_beacons_sweep, run_channel_sweep, run_harmonic_sweep, run_route_sweep, run_sphere_sweep,
};

fn main() {
    let s = run_sphere_sweep();
    let c = run_channel_sweep();
    let h = run_harmonic_sweep();
    let b = run_beacons_sweep();
    let r = run_route_sweep();

    println!(
        concat!(
            "{{\n",
            "  \"sphere\": {{\"threshold_pairs\": {}, \"arc_checks\": {}, ",
            "\"n77_leaks\": [{}, {}, {}], \"n77_max_heights\": [{:.12}, {:.12}, {:.12}], ",
            "\"moment_max_err\": {:.15e}}},\n",
            "  \"channels\": {{\"odd_moduli_checked\": {}, \"gauss_pairs_checked\": {}, ",
            "\"gauss_max_err\": {:.15e}, \"semiprimes_checked\": {}, ",
            "\"n77_record\": [{}, {}, {}, {}, {}, {}, {}, {}]}},\n",
            "  \"harmonics\": {{\"semiprimes_checked\": {}, \"below_half_first\": {}, ",
            "\"global_min_pair\": {:.12}, \"max_c\": {}, ",
            "\"n8137_harmonics\": [{:.12}, {:.12}], \"n77_cubic\": [{}, {}, {}, {}]}},\n",
            "  \"beacons\": {{\"semiprimes_checked\": {}, \"folding_checks\": {}, ",
            "\"s2_recoveries\": {}, \"s4_recoveries\": {}, \"s4_r5_exceptions\": {}, ",
            "\"moment_checks\": {}, \"linear_in_range\": {}, \"mask_poles\": {}, ",
            "\"proxy_exact_and_splits\": [{}, {}], ",
            "\"n8137_beacons\": [{}, {}, {}, {}, {}, {}, {}, {}, {}, {}], ",
            "\"smooth_iff_matches\": {}}},\n",
            "  \"route\": {{\"unpack_checked\": {}, \"toll_checks\": {}, ",
            "\"n539_cost\": {}, \"n847_cost\": {}}}\n",
            "}}"
        ),
        s.threshold_pairs,
        s.arc_checks,
        s.n77_leaks[0],
        s.n77_leaks[1],
        s.n77_leaks[2],
        s.n77_max_heights[0],
        s.n77_max_heights[1],
        s.n77_max_heights[2],
        s.moment_max_err,
        c.odd_moduli_checked,
        c.gauss_pairs_checked,
        c.gauss_max_err,
        c.semiprimes_checked,
        c.n77_record.0,
        c.n77_record.1,
        c.n77_record.2,
        c.n77_record.3,
        c.n77_record.4,
        c.n77_record.5,
        c.n77_record.6,
        c.n77_record.7,
        h.semiprimes_checked,
        h.below_half_first,
        h.global_min_pair,
        h.max_c,
        h.n8137_harmonics.0,
        h.n8137_harmonics.1,
        h.n77_cubic.0,
        h.n77_cubic.1,
        h.n77_cubic.2,
        h.n77_cubic.3,
        b.semiprimes_checked,
        b.folding_checks,
        b.s2_recoveries,
        b.s4_recoveries,
        b.s4_r5_exceptions,
        b.moment_checks,
        b.linear_in_range,
        b.mask_poles,
        b.proxy_exact_and_splits.0,
        b.proxy_exact_and_splits.1,
        b.n8137_beacons.0,
        b.n8137_beacons.1,
        b.n8137_beacons.2,
        b.n8137_beacons.3,
        b.n8137_beacons.4,
        b.n8137_beacons.5,
        b.n8137_beacons.6,
        b.n8137_beacons.7,
        b.n8137_beacons.8,
        b.n8137_beacons.9,
        b.smooth_iff_matches,
        r.unpack_checked,
        r.toll_checks,
        r.n539_cost,
        r.n847_cost,
    );
}
