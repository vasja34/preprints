# Direct modular images

The control uses Rust 2024, Cargo, the standard library and checked release arithmetic. From the [reader folder](../../README.md) run

```bash
cargo test --release --offline --locked --manifest-path src/rust/Cargo.toml
cargo run --release --offline --locked --manifest-path src/rust/Cargo.toml
```

The first command tests pivoting against enumeration for all 2 by 2 matrices modulo 3 and 9, with additional singular and dimension checks. The second prints a tab-separated table with 4,096 data rows. Set `CARGO_TARGET_DIR` outside the reader folder to keep it unchanged. The article driver does this automatically.

The [library](src/lib.rs) builds the initial submodules, inserts the coefficient columns and computes two image lengths by elimination in the ring of integers modulo 3 to the power k. The first length uses the actual columns through j. The second adds full coordinates for the rational prefix i. Their difference in units of 1/1536 is the final column. No suffix-rank formula enters the elimination.

For each three-bit pattern take d copies at odd weight and 6 − d at even weight. Tag each copy independently in three coordinates from 0 through 3. A raised mark retains its own zero tag. The reference contains the 00 sector of X,Z and the sums of paired axes from 01 and 10 with matching Y and tags. Each linked block has width at most two. Identical blocks are counted together. The original reference stays in place when a threshold moves.

Depths h = 2, 3, both masses and d = 3, 4, 5, 6 give 4,080 anchored results. Sixteen extra cases remove the reference and read the final size. At d = 3 the triple has the independent rank. The other d values exercise ranks in the parity bounds. The tests compare every address, unit and tag against [the exact rational scan](../python/README.md) and check the deterministic table digest. A disagreement is a failure, with no numerical tolerance. The [article](../../microscope-telescope.pdf#page=17) explains which local hypotheses these finite matrices test and why the d = 4 model fails the full auxiliary comparison at mass 2/3.

## A moving threshold

```bash
cargo run --release --offline --locked --manifest-path src/rust/Cargo.toml -- --critical
cargo run --release --offline --locked --manifest-path src/rust/Cargo.toml -- --nested
```

Both calls scan ten rational masses at depths two and three. Each table has 5,100 rows. Divide the entries in A0, Ap, B0 and Bp by D on that row to get four image lengths. In the names, 0 indicates threshold zero and p indicates the chosen raised mass. The all-A and all-B central marks are fixed throughout a scan for a given p. Each mass gets its own preparation.

[critical.rs](src/critical.rs) fills the central triple sector first, with a different allocation of the 27 word weights from the Python construction. It checks all mixed pair marginals and computes the two channels on separate pairs of axes. At p = a/b the integer denominator for its table is 72b³.

[nested.rs](src/nested.rs) groups the alternative weights in four-dimensional blocks, with a shared diagonal reference and a tilted line for B. Each vector is represented by a four-bit mask, then expanded to its four integer entries for elimination. The denominator is 864b⁴. Column join gives the central B sum. H1 and H2 give the central auxiliary ranks. The next six entries are intersections with X, Y and Z in the same order at the two auxiliary cuts. H2Xp minus H1Xp measures how much of the raised X lies between the cuts. After division by D it must be p/3. The larger auxiliary cut fails when the tilted block is replaced by the ordinary one. A test makes this substitution.

The [exact comparisons](../../tests/test_threshold.py) exercise both tables, including the closed error endpoint. The finite scans supply no normal law at other thresholds. See [the failed mixed comparison](../../microscope-telescope.pdf#page=14).
