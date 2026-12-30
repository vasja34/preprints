# Reconstructing the finite examples in Rust

**Website** <https://vasja34.github.io/preprints/math-pure/flag-resolution/>

From the extracted article directory run `bash src/verify_results.sh --quick` to check formatting, Clippy, a release build, unit tests, documentation and the independent comparison, along with the Python, browser and report tests. This mode skips the proof build. Use a Rust toolchain with edition 2024, Cargo, rustfmt and Clippy. The crate has no external dependencies. Integer overflow checks are enabled in release mode.

For the native comparison alone use the following commands in Bash. Build outside the article directory.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --release --locked --offline --manifest-path src/rust/Cargo.toml
cargo test --release --locked --offline --manifest-path src/rust/Cargo.toml
python3 -IB src/python/reference.py --compare "$CARGO_TARGET_DIR/release"
```

The [executable](src/main.rs) accepts no arguments. Its standard output is a deterministic stream of 42,756 ASCII lines, with decimal integers, single spaces and an LF at every line end. The [reference](../python/reference.py) generates the lines independently and checks the complete stream, including order, against [the Rust computation](src/lib.rs). Expect `Native rows agree byte for byte.` A difference reports the first differing record. The digest is recorded in the [test guide](../../tests/README.md).

| Tag and rows | Fields in order | Independent methods |
|---|---|---|
| `grid` · 2,379 | Length, cuts, numerator on scale 30 | Python evaluates the signed table directly. Rust sums ranks from signed midpoints and mixture weights. |
| `field` · 1,323 | Prime, row, codes for A, B, C, integer dimension | Python evaluates the expected rank formula. Rust builds the constraint matrix and eliminates over each prime field. |
| `phase` · 39,054 | m, three numerators, three single counts, pair counts 12, 13, 23 and triple count, all seven counts scaled by 64 | Python partitions the active intervals exactly. Rust enumerates the full product of midpoint choices. |

For the grid the nonnegative drops are 7, 4, 2, 1, 1 in thirtieths, followed by zeros. Negative thresholds use reflection. Each ordered tuple of length one to three uses integers from −6 to 6. This includes ties between input cuts and a vanishing weight.

For each of 2, 3 and 5 the four input codes per label are −1, 0, 1 and 2. Code 2 means omitted. Skip the all-omitted case. **Record order is A, B, C.** Read a triple as T(C,A,B) in the paper. Rows 0, 1, 2 and 6 use the four regular shifts 0, 1/2, 1/4 and 1/6. Rows 3, 4 and 5 change the mixed triple with central A, B and C respectively. Coefficient extraction at one uses binomial coefficients, so small characteristic causes no division by factorials.

For m = 3 and 6 the radius is one. Numerators are ordered with repetition from −4(m + 1) to 4(m + 1) and have denominator 4m. Each cell has four possible midpoint phases. The computation visits all 4ᵐ assignments, using the same point for tied cuts. At most three cells can change the readings, which explains the exact scale 64. Subtract the target after taking the mean. To get a normalized rank divide the scaled count by 64 × 2m.

The ranges are fixed fixtures. The comparison neither estimates an infinite tail by sampling nor proves the general inequalities.
