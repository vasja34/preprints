"""Independent pytest suite verifying Python reference calculations and controls.csv."""
from __future__ import annotations

import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src" / "python"))
import reference as ref


def test_monotone_rebound_and_shift_counter():
    c1 = ref.run_monotone_rebound()
    assert c1["c95_10_mod_85"] == 1
    assert c1["gcd_prefix_85"] == [85, 17, 17, 1]
    assert c1["monotone_exact_all"] is True
    assert c1["rebound_composites_at_2p"] == 35

    c2 = ref.run_shift_counter()
    assert c2["rank_77_k3"] == 4
    assert c2["bad_count_77_3_3"] == 0 and c2["bad_count_77_4_3"] == 1
    assert c2["all_full_rank"] is True and c2["counter_mismatches"] == 0


def test_newton_kempner_cycle_unions_and_corridor():
    c3 = ref.run_newton_and_cycles()
    assert (c3["kempner_256"], c3["kempner_65536"], c3["kempner_19683"]) == (10, 18, 21)
    assert c3["brute_matches_recurrence_3_to_20"] is True
    assert c3["u_79"] == 19_746_989_890_722_951_446

    c4 = ref.run_corridor_controls()
    assert c4["cell_1891_2_1"] == 31
    assert c4["fast_1891_11"] == 61
    assert c4["fast_114189877_27"] == 1
    assert c4["cells_114189877_27"] == 756
    assert c4["sweep_hybrid_all_exact"] is True


def test_lost_bit_dual_phase_and_band_factorizer():
    c5 = ref.run_lost_bit_controls()
    assert c5["sz_183641_global"] == [429, 435, 443, 453]
    assert c5["unshifted_183641_global"] == [429, 435, 437, 443, 445, 451, 453]
    assert c5["unshifted_183641_r1"] == [429, 437, 445, 453]
    assert c5["parity_shifted_183641_r1"] == [429]
    assert c5["sweep_parity_shifted_exact"] is True

    c6 = ref.run_dual_phase_controls()
    assert c6["clock_1891_powers"] == [4, 9, 25]
    assert c6["quad_1891_z945"] == [1220, 1831]
    assert c6["trace2_1891"] == 549
    assert c6["peaks_3569"] == [20, 636, 1168, 1784]
    assert c6["unique_full_hit_3569"] == 1784
    assert c6["sweep_criterion_exact"] is True
    assert c6["haar_pythagoras_exact"] is True
    assert [f for _, f in c6["band_factors"]] == [31, 43, 409, 10_007, 65_537]


def test_montgomery_2880_schedule_and_controls_csv():
    c7 = ref.run_montgomery_and_schedule()
    assert c7["curves_tested"] == 24 and c7["pairs_tested"] == 2880
    assert c7["all_content_exact"] is True and c7["all_rescale_exact"] is True
    assert c7["witness_v11_5p_plus_2p"] == 2 and c7["witness_v11_6p_plus_p"] == 0
    assert c7["witness_same_projective_point"] is True
    assert c7["horizon_invariance_exact"] is True and c7["quotient_fiber_exact"] is True
    summary = ref.compute_summary()
    ref.check_controls_csv(ROOT / "src" / "python" / "controls.csv", summary)
    assert math.gcd(114_189_877, 10_007) == 10_007


def test_reader_lab_tables_match_reference():
    """Verify every numerical preset in visualizations/tables.js against live arithmetic."""
    import json
    import re

    src = (ROOT / "visualizations" / "tables.js").read_text(encoding="utf-8")
    body = src.split("=", 1)[1].strip().rstrip(";")
    body = re.sub(r'(?m)^(\s*)([A-Za-z_][A-Za-z0-9_]*)(\s*:)', r'\1"\2"\3', body)
    body = re.sub(r'([{,]\s*)([A-Za-z_][A-Za-z0-9_]*)(\s*:)', r'\1"\2"\3', body)
    data = json.loads(body)

    # 1. Corridor presets
    for rec in data["corridorPresets"].values():
        n, p, q, b = rec["n"], rec["p"], rec["q"], rec["b"]
        assert p * q == n and rec["cells"] == b * (b + 1)
        hit_val = ref.fast_corridor(n, b)
        assert (hit_val > 1) == rec["hit"]
        if rec["hit"]:
            m = re.search(r"\(a = (\d+), j = (\d+)\).*T = (\d+), d = (\d+), gcd = (\d+)", rec["firstHit"])
            assert m, rec["firstHit"]
            a, j, T, d, g = (int(x) for x in m.groups())
            assert T == math.isqrt(4 * a * n) + j
            assert T * T - 4 * a * n == d * d
            assert math.gcd(n, T + d) == g and 1 < g < n

    # 2. Lost-bit / Steinfeld-Zheng presets
    for rec in data["lostBitCases"].values():
        n, p, q, d_val, r = rec["n"], rec["p"], rec["q"], rec["d"], rec["r"]
        assert p * q == n and p % d_val == r and q % d_val == r
        h, k = (p - r) // d_val, (q - r) // d_val
        assert rec["khDiff"] == k - h
        assert rec["khOdd"] == ((k - h) % 2 == 1)
        lo, hi = rec["lo"], rec["hi"]
        assert lo == math.isqrt(n - 1) + 1 and hi == math.isqrt((9 * n) // 8)
        m_half = d_val // 2
        sz_r = [t for t in range(lo, hi + 1) if (2 * t) % (d_val * d_val) == (r + pow(r, -1, d_val * d_val) * n) % (d_val * d_val)]
        assert rec["szRoot"] == sz_r
        if rec["khOdd"]:
            par = [t for t in range(lo, hi + 1) if (t * t - n - m_half * m_half) % (8 * m_half * m_half) == 0 and t % 4 == r % 4]
            assert rec["parityRoot"] == par

    # 3. Dual-phase presets (exact element orders, lcm, trace peaks, unique full hit)
    def mul_q(u, v, d_val, mod):
        return ((u[0] * v[0] + d_val * u[1] * v[1]) % mod, (u[0] * v[1] + u[1] * v[0]) % mod)

    def pow_q(z, exp, d_val, mod):
        res, base = (1, 0), z
        while exp > 0:
            if exp & 1:
                res = mul_q(res, base, d_val, mod)
            base = mul_q(base, base, d_val, mod)
            exp >>= 1
        return res

    def ord_q(z, d_val, mod):
        cur = (1, 0)
        for step in range(1, mod + 5):
            cur = mul_q(cur, z, d_val, mod)
            if cur == (1, 0):
                return step
        raise AssertionError("order not found")

    for rec in data["dualPhaseCases"].values():
        n, p, q, d_val = rec["n"], rec["p"], rec["q"], rec["d"]
        assert p * q == n
        assert rec["clockPowers"] == [pow(base, rec["c"], n) for base in (2, 3, 5)]
        z = tuple(rec["z"])
        target = pow_q(z, (n - 1) // 2, d_val, n)
        assert list(target) == rec["zTarget"]
        assert (2 * target[0]) % n == rec["trace2"]
        a = ord_q((z[0] % p, z[1] % p), d_val, p)
        b = ord_q((z[0] % q, z[1] % q), d_val, q)
        lcm_ab = math.lcm(a, b)
        assert (rec["a"], rec["b"], rec["g"], rec["lcm"]) == (a, b, math.gcd(a, b), lcm_ab)
        peaks = [t for t in range(lcm_ab) if pow_q(z, t, d_val, n)[0] == target[0]]
        full = [t for t in range(lcm_ab) if pow_q(z, t, d_val, n) == target]
        assert rec["peaks"] == peaks and full == [rec["uniqueHit"]]
