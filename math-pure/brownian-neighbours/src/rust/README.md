# Independent control

**Website** <https://vasja34.github.io/preprints/math-pure/brownian-neighbours/>

The control enumerates ternary words and pairs rises with falls by index. It enumerates the mixed triples by bits, uses a series and Simpson integration for the signed gap, Newton iteration for the best band, and an exponential series for prediction. The Python route uses a queue, normal tails, midpoints, bisection and a direct integral for prediction. The comparison uses printed decimal precision on the finite grid.

[Library](src/lib.rs) · [output](src/main.rs) · [manifest](Cargo.toml) · [locked version](Cargo.lock). Run `cargo test --release --locked --offline` here. The reader command compares the executable output with the [Python calculation](../python/reference.py).
