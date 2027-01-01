**Website** <https://vasja34.github.io/preprints/math-SO/ternary-cost/>

# Local transfers and graph checks

Run `python3 src/python/reference.py` from the reader root with Cargo available. It builds the no-dependency crate in release mode if needed. The native executable reads the component digits embedded at build time, computes determinants and two integer solves by column replacement, then reads the generated triples. Every internal slot and output is counted. Incoming degrees, distinct siblings and forward and reverse reachability are tested. The component arithmetic uses checked signed 64-bit integers for these ten fixed small matrices. It is separate from the sparse integer elimination in Python.

For unit tests in this directory use `cargo test --release --offline --locked` with a writable external `CARGO_TARGET_DIR`. The negative tests deliberately introduce duplicate children and disconnected components. [Results and fixtures](../../tests/README.md).
