# [Splitting and Observation: A Quarter Turn<br>Can Hide from Every Single-Input Test](hidden-laws.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can one button do both jobs?

Keep the arrow pointing right. Make the arrow pointing up disappear. You may press one button. The four cards below are your choices. A circle gives the result for the right arrow **E** and a square gives the result for the up arrow **N**. The diagonal is **D** and zero means no movement. Predict whether one card will work.

![Four cards pair East and North outputs as zero with zero, East with North, North with Diagonal, and Diagonal with East.](visualizations/cards.svg)

The only circle showing E is on Keep. Its square says N. The only square showing zero is on Erase. Its circle says zero. So both requests can be met separately and the joint request fails. Change the second request to keeping N and one card works.

Now work on a two-by-two board where two steps in any direction return you to the start. Check the diagonal by adding the two destinations on each card. On Shift, N + D gives E because the two upward steps cancel. The four sums are 0, D, E and N. Thus every nonzero input can go anywhere. Zero always stays put. Giving someone all sixteen possible cards changes none of those separate lists.

## From the cards to a law

A quarter turn here means an operation whose second application reverses every arrow. The two machines come from [two seven-type splitting tables](hidden-laws.pdf#page=1). Their lists of destinations agree even on the whole integer plane. Only one admits a quarter turn. The other would have to look like Keep modulo two. Its square would then look like Keep modulo four, where West and East differ.

[Read Two Arrows, One Rule](hidden-laws-companion.pdf) or [open the offline Reader Lab](dashboard.html). Try a fresh request such as (6, −9) → (15, 12). Both destinations are multiples of three. Change 12 to 13 and the greatest common divisor excludes it. The Lab builds a witness when one exists. Open the local HTML file directly in a browser if an archive viewer shows its source.

## The results

- [Local agreement](hidden-laws.pdf#page=3) explains why the complete set of joint outputs on one basis pair determines the ring.
- [The embedded range](hidden-laws.pdf#page=5) describes exactly which rings come from binary splits for a free rank-two class group and a stationary subgroup of finite index. The [tree construction](hidden-laws.pdf#page=9) allows repeated children.
- [The decision table](hidden-laws.pdf#page=8) determines whether a realized record forces yes, forces no or admits both. [Periods 5 and 25](hidden-laws.pdf#page=16) show why the answer for a given ring may differ from what its full record implies.
- In a [different experiment](hidden-laws.pdf#page=18) the unsigned multiplication is supplied and joint length readings recover signs up to basis reversals.

The references in the paper credit earlier results on invariant lattices, reflexivity, quadratic orders and norm identities. The complete binary realization is an additional condition. The marked coordinates and the choice of observer are explicit.

## Reproduce the results

Keep the directory together. See [prerequisites and outputs](tests/README.md). Use the commands from its root.

```bash
python3 -IB src/python/reference.py
python3 -IB src/python/trees.py 5 25 --axis 5 1 0 1 1 --emit > table.csv
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --lean --offline
bash src/verify_results.sh --offline
```

The second command creates a binary rule for every one of 2,082 types. This realizes the restricted example with periods 5 and 25. See [the constructor inputs](tests/README.md) for a new case. Omit the output option and redirection for a size check.

The first command checks the lifts, 34 representative tables and binary signs. The quick run adds Rust enumeration, 24 local checks, browser tests, report controls and source checks. It skips compilation of proofs and kernel replay. The Lean mode runs just the formal path. The last command runs both parts. Omit `--offline` to allow dependency setup.

Every run prints its directory below `$XDG_CACHE_HOME/absolute-shtuka/hidden-laws/runs`, defaulting to `~/.cache` for the cache root. The terminal verdict is saved as `formal-verification.txt` beside `stages.tsv`. Each PASS points to its check, a FAIL includes the reason and a log, and a SKIP identifies a mode or unmet prerequisite. A failed run exits nonzero and leaves its partial report. Quick mode must say SKIPPED.

The [proof index](src/lean/results.csv) and [scope notes](src/lean/README.md) distinguish 13 theorems and four definitions. Lean checks local agreement, matrix implications, the integral obstruction and examples. The general embedded range, decision classification, small census, graph certificates and sign recovery are outside the formal claim. Only the standard foundations `propext`, `Classical.choice` and `Quot.sound` are permitted.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.NT` — Number Theory · `math.CO` — Combinatorics
- **[MSC2020](https://msc2020.org/)** Primary `16S50` · Secondary `11R54`, `15B36`, `05C50`, `17A75`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/hidden-laws>\
**Website** <https://vasja34.github.io/preprints/math-SO/hidden-laws/>\
**DOI** <https://doi.org/10.5281/zenodo.25804788>

Send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com). Codex provided AI assistance in writing, mathematics, programming and illustrations.

```bibtex
@misc{MoldavskyHiddenLaws2026,
  doi = {10.5281/zenodo.25804788},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {{Splitting and Observation: A Quarter Turn Can Hide from Every Single-Input Test}},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-SO/hidden-laws/},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 30 December}
}
```
