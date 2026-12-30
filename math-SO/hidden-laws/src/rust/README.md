# Finite controls

**Website** <https://vasja34.github.io/preprints/math-SO/hidden-laws/>

Run the [verification driver](../../tests/README.md) to keep outputs outside the reader directory. The standard-library crate uses overflow checks in release mode.

`hidden-laws-controls` prints canonical strongly connected tables of sizes one through six with rational corank two. Enumerate unordered children in discovery order, check reverse reachability, eliminate modulo 127 and retain one code per orbit. The minor bound for six names is 125. Python renumbers every archived representative in all ways and recomputes the elementary divisors.

`spectrum` writes spectrum.csv in the working directory. It compares direct trace and determinant searches with grouping by primitive stable lattices at 24 local marks. The table concerns the prescribed rings. The proof of graph realization is separate.

For isolated tests, use `cargo test --release --locked --offline` from this directory with an external CARGO_TARGET_DIR. The library tests check the second column determined by a first column and reject inputs outside the binary plane.
