# Exact native calculations

**Website** <https://vasja34.github.io/preprints/math-SO/arithmetic-laws/>

Run the commands from the [reader folder](../../README.md) with a Rust toolchain supporting the 2024 edition. The crate has no third-party dependencies. [Cargo.toml](Cargo.toml) keeps overflow checks enabled in the release profile. Cargo uses a fresh output directory below. Keep it outside the reader folder.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --manifest-path src/rust/Cargo.toml --check
cargo clippy --release --locked --offline --manifest-path src/rust/Cargo.toml --all-targets --all-features -- -D warnings
cargo test --release --locked --offline --manifest-path src/rust/Cargo.toml
cargo run --release --locked --offline --manifest-path src/rust/Cargo.toml -- --cost 8 0 15 3
```

Read the last command's rows in order of possible residue. The list lengths are 3, 1, 1, 3. The withheld price is 5. To run the same problem through [another implementation](../python/pricing.py), use `python3 -IB src/python/reference.py --cost 8 0 15 3`. The [driver](../../tests/README.md) also compares every stored table, including an exhaustive decision-tree search for the smaller promises.

## Input to the executable

After the separating `--` in the last command give one of the [table stems](../README.md) or a request below. Parameters are decimal integers of magnitude at most 256. M is the level, from 0 through 48. A matrix has rows (A,B) and (C,D). M must divide C, which means C = 0 at level zero.

| Request | Calculation |
| --- | --- |
| `--lift M A B C D` | List signed and corrected outputs for the m + 6 chain at the indicated level. |
| `--inspect M A B C D` | Require 4(AD − BC) &gt; (A + D)². Return the search bounds and minimum, with the separate index at e. |
| `--choose M T N` | For 4N &gt; T², try the roots in increasing order and return a generating lift or `No admissible action`. |
| `--cost M T N H` | Require M positive, 4N &gt; T², a nonempty promise and H from 1 through 16. Return one row per residue. |

A rejected input exits with status 2. A correctly decided empty root search under `--choose` is a successful computation. The [child-list program](../python/from_sheet.py) takes different inputs and distinguishes a mathematical impossibility with exit 1.

## Checks by method

- [Boards](src/boards.rs) and [the seven-name calculation](src/seven.rs) verify replacement lists at the level of raw pieces. [Compressed lists](src/compressed.rs) provide an alternative family. [Uniform arity](src/arity.rs) constructs presentations with distinct siblings.
- [Reduction](src/area.rs) strictly decreases the leading coefficient on an exchange. The [Python comparison](../python/readings.py) tests every point in the bounding rectangle. Both include the sign change needed for a negative leading coefficient.
- [Questions](src/queries.rs) implements the two pricing strategies. [Spectra](src/spectrum.rs) compares levels using modular tests. [Worked examples](src/examples.rs) check the boards, products and counts.
- The [command parser](src/main.rs) and the [control tests](../../tests/test_controls.py) exercise excluded inputs as well as successes. The input bounds belong to the executable. No answer is inferred from hitting one of those bounds.
