"""Independent pytest suite verifying Python reference calculations and controls.csv."""
from __future__ import annotations

import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src" / "python"))
import reference as ref


def test_divisor_sphere_threshold_and_arc_leaks():
    assert 7 < 2 * math.gcd(7, 77) and 11 < 2 * math.gcd(11, 77)
    assert not (14 < 2 * math.gcd(14, 77))
    eta_star = 0.5 * math.log1p(1.0 / 77.0)
    leaks = [
        len([z for m, _, z in ref.arc_candidates(77, eta_star * s) if m != 77])
        for s in (0.75, 1.5, 4.0)
    ]
    assert leaks == [0, 14, 41]


def test_two_beacons_landmark_8137():
    n, c, r, s, u, v = 8137, 5, 79, 103, 20, 59
    assert r * s == n and u + v == r and (u * u - c) % r == 0
    assert ref.jacobi(c, n) == -1
    a1 = 2 * (v - 3 * u)
    a2 = 2 * abs(a1) - 2 * r
    assert a1 == -2 and a2 == -154
    assert math.gcd(a1 * a1 - 64 * c, n) == r
    assert abs(a1) - a2 // 2 == r
    s2 = 2 * s * ref.quad_kernel(r, u)
    assert s2 == -172834 and math.gcd(s2, n) == s


def test_smooth_order_chain_counterexamples():
    assert ref.jacobi(67, 221) == -1
    z1 = pow(67, 6, 221)
    e1 = ((222 - z1) * 111) % 221
    assert e1 % 17 == 0 and e1 % 13 == 1
    assert ref.jacobi(160, 589) == -1
    z2 = pow(160, 3, 589)
    e2 = ((590 - z2) * 295) % 589
    assert e2 % 31 == 0 and e2 % 19 == 1


def test_optimal_route_unpack_and_controls_csv():
    assert ref.optimal_route_cost(539) == 184877
    assert ref.unpack_route(539, 184877**2) == [(11, 1), (49, 2)]
    assert ref.optimal_route_cost(847) == 456533
    assert ref.unpack_route(847, 456533**2) == [(121, 2), (7, 1)]
    summary = ref.compute_summary()
    ref.check_controls_csv(ROOT / "src" / "python" / "controls.csv", summary)
