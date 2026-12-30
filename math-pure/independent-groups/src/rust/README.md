# Independent control

**Website** <https://vasja34.github.io/preprints/math-pure/independent-groups/>

The [Rust library](src/lib.rs) represents each column by a byte. Projected cells are intersections of masks. For four columns the squared numerator is four times the number of complementary pairs with exactly one selected row. This follows by subtracting the translate by 111 and summing the squares of the four odd parity components. For seven columns Parseval gives s(8−s) at selection size s.

The Python program computes the dot products of three binary entries and sums squared column imbalances directly. The programs agree on each integer count, including all 510 event energies. The 54 floating-point comparisons of conditional and angular integrals are separate Python checks.

[Library](src/lib.rs) · [output](src/main.rs) · [manifest](Cargo.toml) · [locked version](Cargo.lock). Run `cargo test --release --locked --offline` here. The reader command compares the executable output with the [Python calculation](../python/reference.py).
