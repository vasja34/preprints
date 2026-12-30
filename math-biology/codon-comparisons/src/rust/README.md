# Independent finite control

**Website** <https://vasja34.github.io/preprints/math-biology/codon-comparisons/>

Run from this folder with stable Rust supporting edition 2024. There are no third-party crates. Direct build products outside the reader folder.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline
```

[The library](src/lib.rs) starts from the 27 printed rows of [tables.tsv](../python/tables.tsv). Its four tests use integer arithmetic. They enumerate independent blocks by placing contracted components, count minimum covers by branching on the first chosen member of an obligation, minimize worst remaining depth over all informative masks and separate context pairs by bit sets. Counts and witnesses are checked against [Python results](../python/costs.csv), including branches and records.

[Python](../python/reference.py) uses a matching recurrence, connected components of overlapping lists, a fixed branching strategy with a five-entry obstruction, and direct context enumeration. Both implementations use the same input and mathematical conventions. A match checks calculations conditional on those data.
