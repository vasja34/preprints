//! CLI entrypoint emitting either canonical JSON (`--json`) or a human-readable summary.

use shorter_not_faster_controls::run_all;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let summary = run_all();
    if args.iter().any(|a| a == "--json") {
        println!("{}", summary.to_canonical_json());
        return;
    }
    println!(
        "Cost/depth: W1 {} < {} ({}); trade371 again84 {}/{}; depth peak t*={}; slope sep violations={}",
        summary.c1_cost_depth.w1_base_cost,
        summary.c1_cost_depth.w1_new_cost,
        summary.c1_cost_depth.w1_shorter_is_slower,
        summary.c1_cost_depth.trade_again84_fewer_slower,
        summary.c1_cost_depth.trade_again84_fewer_total,
        summary.c1_cost_depth.depth_peak_12_3_t,
        summary.c1_cost_depth.slope_sep_violations,
    );
    println!(
        "Paired/cold: G vs Z3 flips={} (total {}, union {}); Q vs P 20k flips={} (total {}, union {}); batch perm {} ({}); cold break-even {}",
        summary.c2_paired_cold.paired_g_z3_flips,
        summary.c2_paired_cold.paired_g_z3_total,
        summary.c2_paired_cold.paired_g_z3_union,
        summary.c2_paired_cold.paired_q_p_20k_flips,
        summary.c2_paired_cold.paired_q_p_20k_total,
        summary.c2_paired_cold.paired_q_p_20k_union,
        summary.c2_paired_cold.batch_perm_all_invariant,
        summary.c2_paired_cold.batch_perm_trials,
        summary.c2_paired_cold.cold_breakeven_all_exact,
    );
    println!(
        "Brackets: W4 width-3={} D=5 {:?} D=7 {:?}; sweep {} checks ({} violations)",
        summary.c3_root_brackets.w4_in_width_three,
        summary.c3_root_brackets.w4_d5_buckets,
        summary.c3_root_brackets.w4_d7_buckets,
        summary.c3_root_brackets.bracket_sweep_checks,
        summary.c3_root_brackets.bracket_sweep_violations,
    );
    println!(
        "Clock support: W5 returning={}/60 x15={} x16={} prof(5)==prof(7)={}; enum {} ({} err); class {} ({} err); paired28 {}/{}",
        summary.c4_clock_support.w5_d6_order60_returning,
        summary.c4_clock_support.w5_x15_returns,
        summary.c4_clock_support.w5_x16_returns,
        summary.c4_clock_support.w5_profile_5_eq_7,
        summary.c4_clock_support.enum_orders_checked,
        summary.c4_clock_support.enum_mismatches,
        summary.c4_clock_support.classification_pairs_checked,
        summary.c4_clock_support.classification_mismatches,
        summary.c4_clock_support.paired28_cases,
        summary.c4_clock_support.paired28_all_exact_products,
    );
    println!(
        "Time window: W6 window={:?} hits=({},{},{}); L=12 {} runs ({} guided err, {} score err)",
        summary.c5_time_window.w6_window,
        summary.c5_time_window.w6_from_0,
        summary.c5_time_window.w6_from_3,
        summary.c5_time_window.w6_from_7,
        summary.c5_time_window.exhaustive_l12_runs,
        summary.c5_time_window.guided_cuts_mismatches,
        summary.c5_time_window.score_preserves_mismatches,
    );
    println!(
        "ECM/Schemmel/dilog: 84-bit k={} xADD({},{};{}) factor={} M_bits={}; Schemmel {} pairs ({} err); dilog {} pairs quad={} cubic={}",
        summary.c6_ecm_schemmel.ecm_84_prime_power,
        summary.c6_ecm_schemmel.ecm_84_r,
        summary.c6_ecm_schemmel.ecm_84_t,
        summary.c6_ecm_schemmel.ecm_84_diff,
        summary.c6_ecm_schemmel.ecm_84_factor,
        summary.c6_ecm_schemmel.ecm_84_m_bits,
        summary.c6_ecm_schemmel.schemmel_pairs_checked,
        summary.c6_ecm_schemmel.schemmel_mismatches,
        summary.c6_ecm_schemmel.dilog_pairs_verified,
        summary.c6_ecm_schemmel.dilog_quad_all_under_1e12,
        summary.c6_ecm_schemmel.dilog_cubic_bound_all_hold,
    );
    println!(
        "Compressed/DFT/Walsh: Frobenius {} pairs ({} err); DFT {} semiprimes err<1e-8={} counts_err={}; W8 8*{}={}+{}={} inv={} tower={}",
        summary.c7_compressed_walsh.frobenius_pairs_checked,
        summary.c7_compressed_walsh.frobenius_mismatches,
        summary.c7_compressed_walsh.dft_semiprimes_checked,
        summary.c7_compressed_walsh.dft_all_under_1e8,
        summary.c7_compressed_walsh.dft_exact_count_mismatches,
        summary.c7_compressed_walsh.w8_sum_sq,
        summary.c7_compressed_walsh.w8_dc_sq,
        summary.c7_compressed_walsh.w8_detail_sq,
        summary.c7_compressed_walsh.w8_parseval_lhs,
        summary.c7_compressed_walsh.w8_involution_exact,
        summary.c7_compressed_walsh.tower_parseval_exact,
    );
}
