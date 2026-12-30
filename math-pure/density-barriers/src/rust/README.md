# Rust computational controls

**Website** <https://vasja34.github.io/preprints/math-pure/density-barriers/>

Zero-dependency Rust 2024 crate (`density-barriers-controls`, `unsafe_code = "forbid"`, `overflow-checks = true`) that independently verifies every finite numerical, algebraic, and statistical control reported in the paper:

1. **CRT modular-map linear algebra (`crt_axes_report`, `mod64_dyadic_bands`):** constructs both the binary admissibility matrices $A_m$ and exact witness-count matrices $C_m$ across all seven CRT axes $m \in \{64, 3, 5, 7, 11, 13, 17\}$ ($M = 16\,336\,320$), verifies exact ranks `(11, 2, 3, 4, 6, 7, 9)` (global rank `99,792`), nonzero counts `(1216, 5, 14, 27, 65, 90, 152)` (global `2,043,595,008,000`), nonzero Gram determinants over $\mathbb{F}_{10^9+7}$ across `8,423,415` distinct scaled tables (`2,949,120` unit tables), minimal three-row dyadic band coverage `{1, 3, 5}` modulo `64`, and invertible vs. unrestricted row-density ranks (`128` vs. `2,187`).
2. **$q$-Elimination and small-map reachability sweeps (`hom_poly`, `verify_elimination_witness`, `small_map_sweep`):** verifies polynomial-neighbor elimination $R_F(p)$ and the short-cofactor bound $r^2 \le 16 K_0 U X$, and measures exact small-map reachability decay across balanced semiprime scales.
3. **Shell-index $K$, public-exponent clock $D$, and unique two-table CRT decomposition (`verify_clock_sweep`, `two_table_crt_decompose`, `check_mod_n2_erasure`):** checks $D \mid (C - J)$ and $2^C \equiv 2^J \pmod N$ across all odd semiprimes $N \le 20\,000$ ($p, q > 3$), verifies unique carry-bounded two-table CRT decompositions, and tests the modulo-$N^2$ lift erasure identity.
4. **Haar flatness and uniform-half TV distance (`check_haar_and_tv`):** verifies $|L - R|/(L + R) \le 1/(2k)$ and exact $\mathrm{TV} = \min(r, P - r)/h$ on periodic indicator maps.
5. **Early-hit census (`early_hit_census`):** compares exact sorted-prime-pair hit rates on $[3X/4, X)$ against the asymptotic law $C_{3/4}\tau$ ($C_{3/4} \approx 1.276139625$).
6. **Walsh–Weil Jacobi-symbol spectra and rank-6 algebraic-torus split (`walsh_weil_dft_check`, `jacobi_squareful_mass`, `rank6_torus_split_118515151`):** computes exact normalized DFT peaks against the Walsh–Weil bound, evaluates the $N = 539 = 7^2 \cdot 11$ Jacobi squareful mass, and reproduces the 6397-bit rank-6 cubic-quadratic torus split $\gcd(118\,515\,151, u^m - 1) = 10\,357$ directly from scratch.

## Run locally

```bash
cd src/rust
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --locked --offline --release --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
cargo run --locked --offline --release
```
