# Independent shift control

**Website** <https://vasja34.github.io/preprints/math-physics/four-quantum-channels/>

The [library](src/lib.rs) and [command](src/main.rs) use stable Rust with the 2024 edition. The crate has no third-party dependencies. Run these commands here with Cargo, rustfmt and Clippy installed. Use a target directory outside the reader folder to keep the extraction clean.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline --workspace
cargo run --release --locked --offline
```

The control enumerates all subsets of coincidence patterns in dimensions 2, 3 and 4, filters by the trace equations and actually shifts the words. It tries all 24 word permutations on the binary square. The Choi matrices here are real zero-one matrices up to a positive scale. In this special case positivity is equivalent to symmetry, zero rows at zero diagonal positions and identical rows at each unit off-diagonal entry. Positive non-completely-positive survivors are recognized by the transpose formula. The two excluded one-sided maps fail Hermiticity on a diagonal unit.

The [Python reference](../python/reference.py) uses common refinements of column partitions and rational Schur complements. Run `python3 -IB src/python/reference.py` in the article root to build the locked release binary and compare the entire output. The two programs also compare counts for address choices, joint questions and a cube exchange.

The report contains 42 tab-separated records. A summary line gives mask count, trace count and symmetry count. A table record contains the positive denominator, three Boolean digits for Hermiticity on the first diagonal unit, positivity and complete positivity, then all support bits in abij order with j fastest. I, D, M and U are the four channels. T is transposition, A and B the one-sided maps and F the extra fair flip. The counts verify finite examples only. See [finite computations](../../four-quantum-channels.pdf#page=18) for the role of the enumeration.
