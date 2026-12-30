# Independent control

**Website** <https://vasja34.github.io/preprints/math-pure/local-prices/>

Choose a basis of the annihilator of the relations. Enumerate subspaces there and restrict each two-coordinate projection to the current basis. Its rank subtracted from two is the dimension needed in the original space. Sort the resulting histograms by the five labelled dimensions. In the second calculation generate adjacent dimension ratios by an integer recurrence and use the multiplicities of the two blocks. The reference implementation instead works in the quotient space and uses an explicit formula for consecutive endpoints.

[Library](src/lib.rs) · [output](src/main.rs) · [manifest](Cargo.toml) · [locked version](Cargo.lock). Run `cargo test --release --locked --offline` here. The reader command compares the executable output with the [Python calculation](../python/reference.py).
