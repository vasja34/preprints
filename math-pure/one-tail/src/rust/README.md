# Independent control

**Website** <https://vasja34.github.io/preprints/math-pure/one-tail/>

For each angle count all 360 midpoints twice. Sum the outcomes of the two Boolean lines and eliminate active columns modulo 7 and 11. All nonzero minors over the rationals are ±1 or ±7, so reduction modulo 11 preserves their ranks. Each angle row gives the angle, eight counts in binary ABC order, intersection, union, repeated test and two raw matrix totals.

Generate two frequency rows of four counts. Compare the squared load sums after each candidate assignment, choosing left on a tie. Each table row lists the inputs, labels, left and right loads in class order and the number of corrections for each class.

[Library](src/lib.rs) · [output](src/main.rs) · [manifest](Cargo.toml) · [locked version](Cargo.lock). Run `cargo test --release --locked --offline` here. The reader command compares the executable output with the [Python calculation](../python/reference.py).
