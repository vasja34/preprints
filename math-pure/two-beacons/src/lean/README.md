# Formal Verification in Lean 4 (`TwoBeacons`)

**Website** <https://vasja34.github.io/preprints/math-pure/two-beacons/>

This library formalizes the discrete, algebraic, finite-field, and divisor-lattice components of **Two Beacons on Frequency One: Orthogonal Character Channels, Divisor Spheres, and Optimal Route Costs for Integer Factorization in an Absolute Shtuka** under pinned Lean `4.37.1` and Mathlib `58f6e1ab`.

## Import Roots and Module Map

- **`TwoBeacons`** (7 modules, 143 theorems / 178 indexed declarations):
  - `TwoBeacons/DivisorSphere.lean` (14 theorems, 3 defs): diameter-sphere characterization, empty interior, `log 2` contrast gap, threshold criterion, orthogonal divisor projection, hyperbolic-arc folding, and exact sharpness of the alien-free coherence half-width `η*(N) = (1/2) log(1 + 1/N)`.
  - `TwoBeacons/Channels.lean` (17 theorems, 6 defs): quadratic-character lag-1 sum `-1`, square-root CRT factorization, exact channel separation `U = χ_r` and `V = χ_s`, orthogonality, fixed-lag factor readouts `C_U(1) = -s` and `C_V(1) = -r`, conic point counts `T(1) = (r-1)(s-1)` and `T(a) = (r-1)(s+1)`, and the exact sampling-variance identity `∑ (Ξ(z) - s)^2 = N (N^2 - 2 N s - s^2)`.
  - `TwoBeacons/Harmonics.lean` (8 theorems): 50% harmonic-pair floor `max(|x|, |2 x^2 - 1|) ≥ 1/2`, sign-definite cubic energy difference `Δ_c`, and exact factor decoding.
  - `TwoBeacons/Beacons.lean` (23 theorems, 3 defs): odd-class triangular telescoping law, `k = 2` folding branches, two-beacon frequency-1 identity `A(1) = 2(v - 3u)`, `r ∣ A(1)^2 - 64c`, 1/3 triangular two-harmonic floor, parity grid `A(1) ≡ 2 (mod 4)`, non-smallness bound `δ_1^2 ≥ r + 16c`, opposite-branch quadratic and quartic Bernoulli kernels `S_2, S_4`, and quadratic-ring idempotent `e^2 ≡ e (mod r*s)`.
  - `TwoBeacons/FactorPaths.lean` (35 theorems, 5 defs, core Lean only): saturated divisor chains, prime-multiset uniqueness up to permutation, and additive return periods `n / gcd(a, n)`.
  - `TwoBeacons/OptimalRoute.lean` (46 theorems, 18 defs, core Lean only): simultaneous optimality and uniqueness of nonincreasing-prime descent, exact block identity `M(N)^2 = N^(μ+1) d^(μ-1) M(d)^2`, deterministic divisor-free decoder `unpack_correct`, and 1-bit optimal toll equivalence `hit_reveals`.
- **`TwoBeacons.All`** (9 modules, adds `TwoBeacons/Examples.lean`: 10 kernel-decided concrete witnesses covering `N = 77`, `N = 8137`, `N = 221`, `N = 589`, `N = 539`, `N = 847`, and `N = 49`).

## Commands

```bash
bash src/verify_results.sh --lean --offline
```

Every verification run checks source hashes (`tests/lean/sources.tsv`), builds cleanly from scratch, runs `tests/lean/negative_tests.py`, audits both roots via `tests/lean/Audit.lean`, checks `#print axioms` against `[propext, Classical.choice, Quot.sound]`, and executes two independent `leanchecker --fresh -v` kernel replays.
