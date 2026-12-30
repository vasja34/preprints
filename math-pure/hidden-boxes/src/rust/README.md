# Interval integrals

**Website** <https://vasja34.github.io/preprints/math-pure/hidden-boxes/>

The [Rust library](src/lib.rs) integrates products of one-dimensional factors on their true intervals of constancy. This gives both box masses and cumulative values directly. [Python](../python/reference.py) reconstructs the fine cells, regroups them and takes successive prefix sums. The two methods use different denominators internally. Every reported row uses 1/32768. Columns are placement, three right endpoints in sixteenths, original mass, repaired mass, original CDF, repaired CDF. The first bit selects the first axis. One denotes an interior interval.

Run in this directory with stable Rust supporting edition 2024. This crate uses only the standard library.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo fmt --check
cargo clippy --release --locked --offline --all-targets --all-features -- -D warnings
cargo test --release --locked --offline
cargo build --release --locked --offline
python3 -IB ../python/reference.py
```

Expect agreement on 1,000 aggregate rows for eight placements. The [binary](src/main.rs) writes those rows to standard output. An integer outside 0 through 7 must be rejected. The computation checks finite examples. The heat-flow conclusions require the analysis in the paper.
