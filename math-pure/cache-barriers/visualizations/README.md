# Offline Reader Lab (`visualizations/`)

**Website** <https://vasja34.github.io/preprints/math-pure/cache-barriers/>

Builds the single-file offline interactive dashboard `../dashboard.html` with strict SHA-256 CSP digests, zero third-party packages, script-free static fallbacks, print styles, and five live instruments:

1. **Opening prediction puzzle (`#question`):** spoiler-free prediction on the 4×4 unitriangular shift matrix for `N = 77, k = 3` vs. the `O(1)` sliding counter.
2. **Shift matrix rank vs. sliding counter (`#counter`):** live semiprime `(p, q, k, x)` explorer computing F₂-rank and unit-shift counter updates, alongside the `N = 85` binomial rebound witness.
3. **Close-square corridor & Steinfeld–Zheng lost bit (`#corridor`):** `1,891` hit vs. `114,189,877` 756-cell miss, cycle edge-union counts up to `U_79`, and interactive global/per-root/parity-shifted comparison on `183,641` and `2,993`.
4. **Dual phase filter (`#phase`):** half-sum clock, norm-1 quadratic-algebra phase, and 4-vs.-2 trace-alias separation on `N = 3,569` (`d = 3`) and `N = 1,891` (`d = -1`).
5. **Montgomery content path ledger (`#montgomery`):** interactive comparison of `5P + 2P` (`c_11 = 2`) vs. `6P + P` (`c_11 = 0`) on `10y² = x³ + x` for the identical rational point `7P`, plus DAG weight calculator.

Rebuild and verify with:

```bash
python3 -IB visualizations/dashboard.py --write
python3 -IB visualizations/dashboard.py
```
