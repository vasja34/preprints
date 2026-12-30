# Integrating a reversed interval

**Website** <https://vasja34.github.io/preprints/math-pure/common-factors/>

For a bin of integer width w reverse a continuous uniform coordinate on [0,w]. Three times the integral of the squared displacement on its unit cell i is 3(2i+1−w)²+1. [The library](src/lib.rs) adds the cell moments. It builds every ordered subdivision recursively, starting at each possible first line. [The executable](src/main.rs) writes one row per subdivision, sorted by cut mask.

The columns are cut mask, first cut, number of upper bins, largest width, charge in units 1/24576, covariance guarantee in units 1/49152, graph column budget and exact-set column budget. Each cut k/16 contributes 2^(k−1) to the mask. The reference uses direct cubic charges and enumerates the masks.

From this directory run the following commands with Rust supporting edition 2024.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo test --release --locked --offline
cargo build --release --locked --offline
python3 -IB ../python/reference.py
```

Expect agreement on all 32,767 rows. The interval helper rejects lengths outside 1 through 16. These are exact calculations of guarantees, independent of the proof of attainability by a marked graph.
