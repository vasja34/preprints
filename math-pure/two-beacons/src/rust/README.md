# Zero-Dependency Rust Controls (`two-beacons-controls`)

**Website** <https://vasja34.github.io/preprints/math-pure/two-beacons/>

Pure Rust 2024 crate (`unsafe_code = "forbid"`, `overflow-checks = true`, zero external dependencies) reproducing every quantitative sweep and negative control for **Two Beacons on Frequency One**:

1. **Divisor spheres & two-phase separation (`run_sphere_sweep`):** 261,632 `(N, d)` threshold/projection checks (`2 <= N <= 512`), 1,533 continuous hyperbolic-arc `η*(N)` alien-leak checks (`N = 77` leaks `0, 14, 41` with max heights `0, 1/3, 3/4`), and normalized second-moment product recovery.
2. **Orthogonal channels, Gauss sums, conics & variance (`run_channel_sweep`):** Gauss-sum divisor kernel across 127 odd moduli (`3..=255`) plus the even-modulus failure `N = 2, k = 1`, exact orthogonal channels `U, V`, lag-1 factors `C_U(1) = -s, C_V(1) = -r`, conics `T(1), T(a)`, and exact variance `Var(Ξ) = N^2 - 2 N s - s^2` across all 1,464 odd semiprimes `N = rs <= 10,000` (`r, s > 3`).
3. **Harmonic-pair floor & cubic energy (`run_harmonic_sweep`):** exact `(s, 2s)` DFT floor across all 1,464 semiprimes (`528` below `0.5` on single mode, global pair minimum `0.5072`, landmark `N = 8137`: `1.99% -> 99.92%`), and sign-definite cubic collision-energy decoding (`N = 77`: `231 - 253 = -22 -> r = 7`).
4. **Two beacons on frequency one, Bernoulli kernels, moments, idempotent & smooth-order chains (`run_beacons_sweep`):** 20,496 exact folding-law equalities, `S_2` (`1464/1464`) and `S_4` (`1446/1464`, 18 exceptions at `r = 5`), 13,176 even-moment checks (`8,660` in range, `1,542` mask poles), coordinate-free idempotent `e = W_res D_res^-1` vs. failed proxy `\tilde{P}` (`5` exact, `276` splits), exact smooth-order `iff` check across all 1,464 semiprimes, and both necessity counterexamples (`N = 221, c = 67` and `N = 589, c = 160`).
5. **Optimal divisor routes, `unpack`, and 1-bit tolls (`run_route_sweep`):** 2,000 exact `unpack(N, M(N)^2)` reconstructions (`1 <= N <= 2000`, including `539 -> 184877`, `847 -> 456533`) and 19,900 1-bit toll transitions (`2 <= N <= 200`, `1 <= tau < N`).

## Commands

```bash
cd src/rust
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --locked --offline --release --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
```
