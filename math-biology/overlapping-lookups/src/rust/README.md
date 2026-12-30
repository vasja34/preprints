# Independent finite control

**Website** <https://vasja34.github.io/preprints/math-biology/overlapping-lookups/>

Run from this folder with stable Rust supporting edition 2024. There are no third-party crates. Direct build products outside the reader folder.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline
```

[The library](src/lib.rs) reads all 27 ordered rows from [tables.tsv](../python/tables.tsv). Each row has 64 printed outcomes. The control builds the paired graph for a partial grouping, treating each unassigned letter as a distinct mark. It repeatedly deletes vertices with no incoming or no outgoing edge. A surviving disagreement already defeats any extension since further merging cannot separate two identical reports.

The independent [Python calculation](../python/reference.py) instead rejects partial assignments with short periodic collisions and applies decreasing reachability sets to completed assignments. Rust compares the resulting [catalogue](../python/catalogue.csv) byte for byte, including counts of successful partitions. For the standard table it also compares the exact four surviving sets in [partitions.csv](../python/partitions.csv). Additional tests cover short size distributions, the swapped boxes, a constant map and malformed inputs. Both programs use exact integer comparisons here. The shared input and definitions are part of the benchmark. Neither comparison verifies the external transcription itself.
