# Formal Verification in Lean 4 (`CacheBarriers`)

**Website** <https://vasja34.github.io/preprints/math-pure/cache-barriers/>

This library formalizes the algebraic, discrete-valuation, finite-field, combinatorial, and algorithmic components of **Breaking Linear Cache Barriers: Nonlinear Sliding Counters, Dual Phase Filters, and Montgomery Content for Integer Factorization in an Absolute Shtuka** under pinned Lean `4.37.1` and Mathlib `58f6e1ab`.

## Import Roots and Module Map

- **`CacheBarriers`** (9 modules, 171 theorems / 219 indexed declarations):
  - `CacheBarriers/LinearBarrier.lean` (30 theorems, 13 defs): monotone GCD prefix `gcdPrefix`, prime jump `row_jump`, rebound-free threshold `content_bit`, complete window-based factorizer `complete_all`, tilted `N^2` lift collapse `twist_read`, ring-level row independence `independent_ring`, and exact field-rank lower bound `rank_lower_bound_field` (`k + 1 ≤ r_cache`, dyadic corollary `2^b + 1 ≤ r_cache`).
  - `CacheBarriers/NewtonClosure.lean` (24 theorems, 5 defs): falling factorials, iterated forward differences, Kempner finite-precision Newton closure `newton_vanish_mod`, exact hidden-field functional rank `field_rank_exact`, block folding `block_fold_field`/`block_fold_iterated`, cycle edge-union bijection `cycle_edge_union_bijection`, and disjoint-edge lower bound `disjoint_edges_lower_bound` (`2^(r/2)` states).
  - `CacheBarriers/SlidingCounter.lean` (26 theorems, 12 defs): `O(1)`-state nonlinear sliding counter `slide_step`, `units_iff_zero`, `counter_computes_unit_flag`, close-square corridor `corridor` on `b(b+1)` cells, complete hybrid factorizer `hybrid_ok`, quantitative gap bounds (`near_floor`, `bound_gap`, `strip`, `diameter`), and gap-certificate verifier `certify_row`/`blank_corridor`.
  - `CacheBarriers/AddressTree.lean` (20 theorems, 4 defs): 4-branch 2-adic root tree `roots_iff`, exact address membership `exact_address`, splitting theorem `tree_split`, 2-adic sign classification `fibre_signs`/`fibre_relation`, quadratic Newton lift `newton_gain`, and Steinfeld–Zheng reconciliation (`lost_bit_reconciliation`, `center_square_period_shift`, `parity_shifted_square`).
  - `CacheBarriers/DualPhase.lean` (18 theorems): multiplicative half-sum clock `half_sum_clock_exponent`, maximal local clock divisors `local_clock_divisors` (`D_loc ∈ {2, 4, 6, 12}`), norm-1 quadratic-algebra distance phase `dual_left`/`dual_right`/`signed_gap`/`norm_mul`/`norm_start`, and exact 4-vs.-2 trace-alias criterion (`trace_split`, `mixed_necessary`, `mixed_construct`, `mixed_gate`).
  - `CacheBarriers/WaveletFilter.lean` (21 theorems): absolute-shtuka minimal return degree `return_degree`, Frobenius subspace descent `frobenius_subspace_descent`, Haar-orthogonal modular density tower (`scaled_mass`, `orthogonal_detail`, `pythagoras_detail`, `energy_gain`), lifted 2-adic/3-adic congruence filters (`lifted_three`, `lift_eight_even`, `lift_eight_odd`), and carry-ordered two-table band bounds (`visit_bound`, `band_representative`).
  - `CacheBarriers/MontgomeryContent.lean` (13 theorems, 10 defs/structs): biquadratic discriminant `biquadratic_discriminant`, chord identity `chord_middle`, multihomogeneous rescaling (`xadd_rescale`, `xdbl_rescale`), proved residue-field primitivity (`fth_primitive_mod_maximal`, `xdbl_primitive_mod_maximal`), derived unit proportionality `lambda_is_unit_from_primitive`, exact DVR content laws (`content_xadd_valuation`, `content_xdbl_valuation`), and DAG path-weight propagation `dag_weight_propagation`.
  - `CacheBarriers/ScheduleControls.lean` (19 theorems, 4 defs): fixed-horizon permutation invariance (`horizon_invariance`, `unchanged_tail`, `marked_rank`), quotient-fiber periodicity (`shift_multiple`, `quotient_fiber`, `remainder_fiber`), modular-orbit symmetry (`orbit_admissible_iff`, `one_bank_reduction`), log-ratio Jacobian `log_chart_det`, and division-free reciprocal addressing (`reciprocal_identity`, `bins_bound`, `bin_separation`).
- **`CacheBarriers.All`** (11 modules, adds `CacheBarriers/Examples.lean`: 8 kernel-checked witnesses W1–W8 covering `N = 85`, `N = 77`, `m = 65536` / `U_79`, `N = 114,189,877` (756 empty cells), `N = 1,891`, `N = 3,569`, `N = 183,641` / `N = 2,993`, and `10y^2 = x^3 + x` at `ℓ = 11`).

## Commands

```bash
bash src/verify_results.sh --lean --offline
```

Every verification run checks source hashes (`tests/lean/sources.tsv`), builds cleanly from scratch, runs `tests/lean/negative_tests.py`, audits both roots via `tests/lean/Audit.lean`, checks `#print axioms` against `[propext, Classical.choice, Quot.sound]`, and executes two independent `leanchecker --fresh -v` kernel replays.
