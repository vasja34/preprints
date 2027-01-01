**Website** <https://vasja34.github.io/preprints/math-SO/leaf-pairs/>

# Root-first control

The site address above is reserved for deposit. Run these commands in this directory with a stable Rust toolchain supporting edition 2024.

```bash
cargo test --release --locked --offline
cargo run --release --locked --offline
```

The binary emits the complete [table](../../tests/fixtures/profiles.csv). The tests compare it byte for byte. The crate has no external dependencies. The [enumerator](src/lib.rs) places the smallest name in the first child at each split. It visits each labelled tree once, verifies the odd double factorial count and retains profiles in nondecreasing depth order. For two to eight leaves it compares support sets, their minimal members, unit witnesses and prices. Complete query masks stop at six. The [independent Python control](../python/reference.py) instead joins deepest nodes and measures common prefixes.

The profile enumeration was adapted from the author's tree-time research control. The appendix specifies all seven nonconstant price arrays in addition to unit prices. The root driver sends Cargo outputs outside the reader tree.
