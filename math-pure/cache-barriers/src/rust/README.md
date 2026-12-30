# Rust Controls (`cache-barriers-controls`)

**Website** <https://vasja34.github.io/preprints/math-pure/cache-barriers/>

Zero-dependency Rust 2024 crate (`unsafe_code = "forbid"`, `[profile.release] overflow-checks = true`) independently reproducing all seven numerical control families and eight primary worked witnesses of **Breaking Linear Cache Barriers: Nonlinear Sliding Counters, Dual Phase Filters, and Montgomery Content for Integer Factorization in an Absolute Shtuka**:

1. Monotone binomial-GCD threshold vs. boundary rebounds (`N = 85`, `2 <= N <= 256`).
2. Offline separable linear cache rank (`k + 1`) vs. `O(1)`-state nonlinear sliding counter (`N = 77, k = 3` and `5 <= N <= 200` sweep).
3. Kempner Newton shift closure (`d(2^8) = 10`, `d(2^16) = 18`, `d(3^9) = 21`) and cyclic edge-union counts (`U_3..U_20` brute-force vs. recurrence, `U_79`).
4. Close-square corridor (`N = 1,891` hit, `N = 114,189,877` 756-cell miss, balanced semiprime sweep).
5. 2-adic address tree, Steinfeld–Zheng lost-bit separation (`N = 183,641`, `N = 2,993`, balanced sweep), and parity-shifted recovery.
6. Dual phase filters: half-sum multiplicative clock, norm-1 distance phase, 4-vs.-2 trace peaks (`N = 3,569` + sweep), Haar-orthogonal density tower, and carry-ordered lifted two-table band factorizer.
7. Exact arbitrary-precision Montgomery differential-addition content across 24 curves and 2,880 pairs, the one-endpoint two-contents witness `10y^2 = x^3 + x` at `ell = 11`, and horizon-permutation / quotient-fiber controls.

```bash
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --locked --offline --release --workspace
RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
cargo run --locked --offline --release -- --json
```
