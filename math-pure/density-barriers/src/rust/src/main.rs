//! Command-line driver printing exact machine-readable verification tables for
//! comparison against `src/python/reference.py` and `src/python/controls.csv`.

use density_barriers_controls::{
    CRT_MODULI, check_haar_and_tv, check_mod_n2_erasure, crt_axes_report, early_hit_census,
    early_hit_constant, jacobi_squareful_mass, landmark_table, rank6_torus_split_118515151,
    small_map_sweep, two_table_crt_decompose, verify_clock_sweep, verify_elimination_witness,
    walsh_weil_dft_check,
};

fn main() {
    let a_axes = crt_axes_report(true);
    let c_axes = crt_axes_report(false);
    for row in &a_axes {
        println!(
            "AXIS A {} {} {} {} {} {} {} {}",
            row.modulus,
            row.rank,
            row.nnz,
            row.gram_det_mod_p,
            row.distinct_tables,
            row.unit_tables,
            row.min_row_nnz,
            row.max_row_nnz
        );
    }
    for row in &c_axes {
        println!(
            "AXIS C {} {} {} {} {} {} {} {}",
            row.modulus,
            row.rank,
            row.nnz,
            row.gram_det_mod_p,
            row.distinct_tables,
            row.unit_tables,
            row.min_row_nnz,
            row.max_row_nnz
        );
    }
    let total_m: u64 = CRT_MODULI.iter().map(|&m| m as u64).product();
    let total_rank: u64 = a_axes.iter().map(|r| r.rank as u64).product();
    let total_nnz: u128 = a_axes.iter().map(|r| u128::from(r.nnz)).product();
    let total_tables: u64 = a_axes.iter().map(|r| r.distinct_tables).product();
    let total_units: u64 = a_axes.iter().map(|r| r.unit_tables).product();
    println!("GLOBAL_MAP {total_m} {total_rank} {total_nnz} {total_tables} {total_units} 128 2187");

    for row in landmark_table() {
        println!(
            "LANDMARK {} {} {} {} {} {} {} {}",
            row.p, row.q, row.n, row.h_root, row.j_offset, row.shell_k, row.c_pub, row.clock_d
        );
    }

    for scale in [256, 1024, 4096, 16_384, 65_536, 262_144] {
        let s = small_map_sweep(scale);
        println!(
            "SWEEP {} {} {}",
            s.scale_x, s.total_pairs, s.reachable_pairs
        );
    }

    let checked_clocks = verify_clock_sweep(20_000);
    let (a, b, k) = two_table_crt_decompose(15, 11, 500, 100);
    let erased = u8::from(check_mod_n2_erasure(2, 1, 15));
    let elim_ok = u8::from(verify_elimination_witness(2, 5, 7, 1, 1, &[-1, 1]));
    let (hl, hr, tv_num, tv_den) = check_haar_and_tv(&[1, 0, 1, 0, 0, 0], 0, 31, 31);
    println!(
        "CLOCK_CRT {checked_clocks} {a} {b} {k} {erased} {elim_ok} {hl} {hr} {tv_num} {tv_den}"
    );

    let c34 = early_hit_constant(0.75);
    let (eh_total, eh_hits) = early_hit_census(40_000, 49, &[5, 10, 15, 20]);
    println!(
        "EARLY_HIT {:.9} {} {} {} {} {}",
        c34, eh_total, eh_hits[0], eh_hits[1], eh_hits[2], eh_hits[3]
    );

    let (ww_max, ww_bound) = walsh_weil_dft_check(11, 13);
    let mass_539 = jacobi_squareful_mass(539);
    let mass_35 = jacobi_squareful_mass(35);
    println!("SPECTRAL {ww_max:.9} {ww_bound:.9} {mass_539:.9} {mass_35:.9}");

    let (diff, g) = rank6_torus_split_118515151();
    println!(
        "TORUS 118515151 {} {} {} {} {} {} {}",
        diff[0], diff[1], diff[2], diff[3], diff[4], diff[5], g
    );
}
