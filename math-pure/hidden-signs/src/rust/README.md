# Independent control

**Website** <https://vasja34.github.io/preprints/math-pure/hidden-signs/>

The Rust control walks each of four signed moves recursively. The reference uses row and column sums on successive tensor axes. The Rust square calculation generates the allowable disagreement pairs directly, while the reference starts from colour columns. Integer ratios use positive 128-bit arithmetic through 46 rows.

[Library](src/lib.rs) · [output](src/main.rs) · [manifest](Cargo.toml) · [locked version](Cargo.lock). Run `cargo test --release --locked --offline` here. The reader command compares the executable output with the [Python calculation](../python/reference.py).
