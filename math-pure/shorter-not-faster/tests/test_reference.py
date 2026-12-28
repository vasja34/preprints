"""Independent pytest suite verifying Python reference calculations and controls.csv."""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src" / "python"))
import reference as ref


def test_cost_depth_and_paired_controls():
    c1 = ref.run_cost_and_depth()
    assert c1["w1_base_cost"] == 1000 and c1["w1_new_cost"] == 1040
    assert c1["w1_shorter_is_slower"] is True
    assert (c1["trade_again84_fewer_slower"], c1["trade_again84_fewer_total"]) == (139, 782)
    assert (c1["trade_main80_fewer_slower"], c1["trade_main80_fewer_total"]) == (121, 380)
    assert (c1["trade_main84_fewer_slower"], c1["trade_main84_fewer_total"]) == (84, 370)
    assert c1["depth_peak_12_3_t"] == 4 and c1["depth_peak_sweep_all_exact"] is True
    assert c1["slope_sep_31_61_gap"] == 30 and c1["slope_sep_violations"] == 0

    c2 = ref.run_paired_churn_and_cold()
    assert (c2["paired_g_z3_total"], c2["paired_g_z3_flips"], c2["paired_g_z3_union"]) == (
        338,
        236,
        456,
    )
    assert (c2["paired_q_p_20k_total"], c2["paired_q_p_20k_flips"], c2["paired_q_p_20k_union"]) == (
        569,
        72,
        605,
    )
    assert c2["batch_perm_trials"] == 100 and c2["batch_perm_all_invariant"] is True
    assert c2["cold_breakeven_all_exact"] is True and c2["cold_breakeven_sample_k"] == 25


def test_root_brackets_clock_support_and_time_window():
    c3 = ref.run_root_brackets()
    assert c3["w4_in_width_three"] is True and c3["w4_grid_checks"] == 256
    assert c3["w4_d5_buckets"] == [2, 3] and c3["w4_d7_buckets"] == [2]
    assert c3["bracket_sweep_checks"] == 17_472 and c3["bracket_sweep_violations"] == 0
    assert c3["segment_balance_violations"] == 0

    c4 = ref.run_clock_support_controls()
    assert c4["w5_d6_order60_returning"] == 12
    assert c4["w5_x15_returns"] is True and c4["w5_x16_returns"] is False
    assert c4["w5_profile_5_eq_7"] is True
    assert c4["enum_orders_checked"] == 600 and c4["enum_mismatches"] == 0
    assert c4["classification_pairs_checked"] == 7500 and c4["classification_mismatches"] == 0
    assert c4["paired28_cases"] == 8 and c4["paired28_all_exact_products"] is True

    c5 = ref.run_time_window_controls()
    assert c5["w6_window"] == [2, 3, 4]
    assert (c5["w6_from_0"], c5["w6_from_3"], c5["w6_from_7"]) == (2, 3, 4)
    assert c5["exhaustive_l12_runs"] == 2548
    assert c5["guided_cuts_mismatches"] == 0 and c5["score_preserves_mismatches"] == 0


def test_ecm_schemmel_dilog_and_compressed_walsh():
    c6 = ref.run_ecm_schemmel_and_dilog()
    assert c6["ecm_84_n"] == "11552463190319537703422197"
    assert c6["ecm_84_prime_power"] == 797
    assert (c6["ecm_84_r"], c6["ecm_84_t"], c6["ecm_84_diff"]) == (5, 2, 3)
    assert c6["ecm_84_gcd_dx"] == "1" and c6["ecm_84_gcd_dz"] == "3497844512629"
    assert c6["ecm_84_factor"] == "3497844512629" and c6["ecm_84_other"] == "3302737771393"
    assert c6["ecm_84_m_bits"] == 1374
    assert c6["schemmel_pairs_checked"] == 105 and c6["schemmel_mismatches"] == 0
    assert (c6["schemmel_77_edge"], c6["schemmel_77_curv"]) == (5, 2)
    assert c6["dilog_pairs_verified"] == 8
    assert c6["dilog_quad_all_under_1e12"] is True and c6["dilog_cubic_bound_all_hold"] is True
    assert c6["band_sat_annihilated"] is True

    c7 = ref.run_compressed_dft_and_walsh()
    assert c7["frobenius_pairs_checked"] == 25 and c7["frobenius_mismatches"] == 0
    assert c7["dft_semiprimes_checked"] == 276 and c7["dft_all_under_1e8"] is True
    assert c7["dft_exact_count_mismatches"] == 0 and c7["dft_35_values"] == [-2, 3, 5, 10]
    assert c7["w8_sum_sq"] == 173 and c7["w8_dc_sq"] == 961 and c7["w8_detail_sq"] == 423
    assert c7["w8_parseval_lhs"] == 1384 and c7["w8_involution_exact"] is True
    assert c7["w8_walsh"] == [31, -3, 5, -1, -13, 13, -7, -1]
    assert c7["tower_depths_checked"] == 4 and c7["tower_parseval_exact"] is True

    summary = ref.compute_summary()
    ref.check_controls_csv(ROOT / "src" / "python" / "controls.csv", summary)


def test_reader_lab_tables_match_reference():
    """Verify every numerical preset in visualizations/tables.js against live arithmetic."""
    import json

    src = (ROOT / "visualizations" / "tables.js").read_text(encoding="utf-8")
    body = src.split("=", 1)[1].strip().rstrip(";")
    data = json.loads(body)

    # 1. Paired contingency presets
    for rec in data["pairedCases"].values():
        assert rec["both"] + rec["onlyBase"] + rec["onlyNew"] + rec["neither"] == rec["n"]
        assert rec["onlyBase"] == rec["onlyNew"]

    # 2. Trade presets
    c1 = ref.run_cost_and_depth()
    assert data["tradeCases"]["again84"]["fewerSlower"] == c1["trade_again84_fewer_slower"]
    assert data["tradeCases"]["main80"]["fewerSlower"] == c1["trade_main80_fewer_slower"]
    assert data["tradeCases"]["main84"]["fewerSlower"] == c1["trade_main84_fewer_slower"]

    # 3. Width-3 bracket presets
    for rec in data["bracketPresets"].values():
        h, a, b, d = rec["h"], rec["a"], rec["b"], rec["d"]
        z = (a * b) // h
        assert z == rec["z"]
        q, r = divmod(z, d)
        expected_buckets = [q] if r + 3 <= d else [q, q + 1]
        assert rec["buckets"] == expected_buckets

    # 4. Clock presets
    for rec in data["clockPresets"].values():
        s, h = ref.split_supported(rec["d"], rec["m"])
        assert (s, h) == (rec["s"], rec["h"]) and rec["returning"] == s

    # 5. ECM replay preset
    c6 = ref.run_ecm_schemmel_and_dilog()
    ecm = data["ecmReplay"]
    assert ecm["n"] == c6["ecm_84_n"] and ecm["primePower"] == c6["ecm_84_prime_power"]
    assert ecm["factor"] == c6["ecm_84_factor"] and ecm["other"] == c6["ecm_84_other"]
    assert ecm["mBits"] == c6["ecm_84_m_bits"]

    # 6. DFT presets
    for rec in data["dftPresets"].values():
        p, q = rec["p"], rec["q"]
        assert p * q == rec["n"]
        assert (rec["dc"], rec["posP"], rec["posQ"], rec["flat"]) == (p + q - 2, p - 2, q - 2, -2)

    # 7. Walsh W8 sample
    ws = data["walshSample"]
    h_vec = ref.walsh3d(ws["x"])
    assert h_vec == ws["h"]
    assert sum(v * v for v in ws["x"]) == ws["sumSq"]
    assert h_vec[0] ** 2 == ws["dcSq"] and sum(v * v for v in h_vec[1:]) == ws["detailSq"]
    assert 8 * ws["sumSq"] == ws["dcSq"] + ws["detailSq"] == ws["lhs"]

