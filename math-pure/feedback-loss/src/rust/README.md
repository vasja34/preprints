# Independent control

**Website** <https://vasja34.github.io/preprints/math-pure/feedback-loss/>

The program enumerates three columns subject to residual row capacities and fills the fourth. It checks the unique joint endpoint directly. In contrast, the Python control chooses the outside rows and caches completions by residual marginals. The integer histograms, two sets of mixtures and rounded Gaussian results are compared line by line. Rust integrates a direct periodization and inverts a numerical cumulative array. The endpoint calculation integrates in score magnitude after a fourth-power substitution. Python uses Fourier inversion and integration in the upper branch. No external numerical crate is needed.

[Library](src/lib.rs) · [output](src/main.rs) · [manifest](Cargo.toml) · [locked version](Cargo.lock). Run `cargo test --release --locked --offline` here. The reader command compares the executable output with the [Python calculation](../python/reference.py).
