# Finite controls

**Website** <https://vasja34.github.io/preprints/math-SO/growth-and-matching/>

The binary enumerates all length assignments for sets of up to three distinct positive inputs and lengths taken from 1 through 12. It checks unordered pairs, calculates cross-products and records rational factors. A separate pass keeps all six orders for each input triple and multipliers 1 through 9. The toy file records the marked example. The library counts ordered purchases by cumulative sums, with checked integer arithmetic and refusal on overflow or requests above 64 picks or budget 500.

From the article root run the following in the same shell. The reference runs the binary in a temporary directory and checks all four fixture files byte for byte. It also compares 1,885 counts from the library against binomial coefficients. No external crates are used.

```bash
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo test --manifest-path src/rust/Cargo.toml --locked --offline --release
cargo build --manifest-path src/rust/Cargo.toml --locked --offline --release
python3 -IB src/python/reference.py
```

The finite tests cannot decide an infinite limit. The mathematical grid is documented in the [paper](../../growth-and-matching.pdf#page=14).
