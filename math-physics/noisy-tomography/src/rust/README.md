# Independent numerical controls

**Website** <https://vasja34.github.io/preprints/math-physics/noisy-tomography/>

This dependency-free Rust 2024 crate is a reference calculation. It reads the same [integer directions](../data/labels.tsv) as the Python solver. Run these commands in the extracted article directory with Cargo, rustfmt, Clippy and Python 3.12.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
(
  cd src/rust
  cargo fmt --check &&
  cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings &&
  cargo build --locked --offline --release &&
  cargo test --locked --offline --release --workspace &&
  RUSTDOCFLAGS="-D warnings" cargo doc --release --locked --offline --no-deps
)
python3 -IB src/python/reference.py compare "$CARGO_TARGET_DIR/release/noisy-tomography-controls"
```

The [driver](../verify_results.sh) performs these checks in its own run directory. Its native build profile enables overflow checks. No network or third-party crate is needed once the toolchain is installed.

## What is independent

- `grid` enumerates the 729 integer triples in [−2,6]³ in lexicographic order. Each tab-separated line gives the three readings, a length-36 decision word, and the final upper numerator over 2³⁶. F means the test matrix failed positivity. R means a positive test went right. L means a positive test retained the left half including equality. Python forms minors and an inverse. [Rust](src/lib.rs) uses the determinant polynomial d, its derivative and the sign of a cubic after clearing denominators. The coefficients come directly from the readings. The size and depth limits bound integer products below 2¹²². The comparison requires byte equality, including the final newline, and the [saved SHA-256](../data/grid.sha256). Expected counts are 1,325 F, 12,207 R and 12,712 L.
- `summary` estimates the critical penalties by rotating the pairing matrix, using −1/μ at the negative eigenvalue closest to zero. Python encloses the threshold by positive pivots on the shifted **inverse**. Check eight estimates against rational midpoints with relative tolerance 10⁻⁸.
- For six triples the Rust scalar solver uses the generalized eigenvalues of the pencil. Compare the three entries to 80 rational bisections with absolute tolerance 10⁻¹⁰. The Python check also requires squared error below 10⁻¹⁸ via the residual of each native trial.
- For thirteen ranks compare Simpson quadrature to both endpoints of the rational enclosures within 10⁻¹¹.

The exact comparison concerns the bounded integer grid. The other three controls are numerical. [Section 11](../../noisy-tomography.pdf#page=14) reports observed discrepancies separately from the acceptance tolerances.
