# [Splitting and Observation:<br>Parity on Row Triples Reveals Which Multiplications Fit](possible-products.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can just one card say different?

A friend hides three lamps and compares each pair. Red compares left and middle, Blue compares left and right, Gold compares middle and right. A card reads 1 for different and 0 for same. Can the cards say **1, 0, 0**? Before looking below, put three coins down tails up and predict which answers change if you turn over the middle coin.

![With all three lamps off the cards read 0,0,0. Lighting the middle lamp changes both dashed sides, Red and Gold, to 1.](visualizations/lamps.svg)

Two cards change together. In fact the two zeros in the proposed answer would make both left and middle agree with right. Red would have to be zero too. On any circuit the number of changes must be even. A single lighting can be misleading. All lamps off works on any wiring. To infer the wiring, ask which triples are even **under every lighting**.

## What we found

Each card compares two lamps at equal distances from a hidden center. A multiplication sets the size of a step. A compulsory even triple reveals three distances between centers. Given all such laws, including where none exist, we construct every possible multiplication length for finitely many distinct centers. The observations may rule out a multiplicative identity. They can never force one. This conclusion needs the full family of answer sheets with the detector names forgotten. A sample does not supply that information.

[Research PDF](possible-products.pdf) · [Illustrated companion](possible-products-companion.pdf) · [Reader Lab](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduction](tests/README.md)

## How to read a distance backwards

On one strip, light a single lamp. If a compulsory triple used it just once, that lamp alone would break the law. Every used lamp occurs twice. With distinct centers the three comparisons form a triangle. Take two of its pairs, (−1, 3) and (3, 5). Their midpoints are 1 and 4. Subtract them and the common 3 cancels. Their gap is 3, half the span of the remaining pair (−1, 5). **A card gives the gap between the other two centers.**

Here is a different instance. There are six tags. The only compulsory triple uses the following inputs. Predict the side on which Gold belongs.

| Card | Radius | Distance disclosed |
|---|---:|---|
| Red | 1 | Blue to Gold |
| Blue | 3 | Red to Gold |
| Gold | 2 | Red to Blue |

Put Red at zero and Blue at 2. Gold can be at 3 or −3. The gaps to Blue would be 1 or 5. Red requires 1. Keep **3**. With a coefficient of length three, the centers on this strip become 0, 6, 9. The other tags must stay outside this strip and can share a strip only in pairs. Give them positions 1, 4, 2. Two strips cannot suffice. Remove those three tags and even length one works.

Try [Recover the strips](dashboard.html#turn) with radii **5, 3, 2**. The rejected side becomes the only one that works. [The illustrated calculation](possible-products-companion.pdf#page=3) explains why a strip is the right unit of distance.

## What is fixed

The three reversible trades are A ≡ AC, B ≡ BC and C ≡ AB on nonempty assemblies. After reduction the signed run coordinates give the join x + y and product δxy with fixed nonzero δ. The detector assigns one bit to each structural class. A card in row i at positive radius x compares the two positions uᵢ ± δx. The same detector serves every row and input on one sheet. Keep the set of all sheets with their row and input labels. Forget the detector names.

1. [Theorem 5.1](possible-products.pdf#page=4) gives exactly the opposite gaps within a strip, measured in units of |δ|. A triple spanning several strips has no law.
2. [Theorem 7.1](possible-products.pdf#page=6) classifies families produced by devices. At least three tags in a strip fix its shape up to translation and reversal. One or two tags impose no restriction.
3. [Theorem 7.2](possible-products.pdf#page=6) constructs every length from **max(1, b + ⌈f/2⌉)** onwards, with b groups tied by triangles and f loose tags. [Theorem 8.1](possible-products.pdf#page=7) identifies the resulting join and product structures up to isomorphism.

A different question fixes the machine and proposes a single sheet. By [Theorem 11.1](possible-products.pdf#page=9), checking up to three **complete rows** at a time suffices, even for infinitely many rows. Each team may use its own detector, chosen before any input. Teams sharing an anchor make shifts that agree on marks. Their shortest common step supplies a row even when the corresponding center was never observed.

Three individual cells can miss a contradiction. On the first machine in the paper, put a single 1 at center zero and radius four. The path 4 → −4 → 6 → −2 → 4 switches once. Its triangle passes. [Try the square](dashboard.html#lines). [Omitting entries](possible-products.pdf#page=14) can destroy every uniform row bound.

### What if you know the surviving answers are genuine?

[Repair of known erasures](possible-products.pdf#page=15) has a different promise. A retained path determines a missing comparison by adding its bits modulo two. Without a path, flip the lamps in one component. With coefficient one, if k distinct intact rows determine every comparison, k − 2 known erasures always allow recovery, while k − 1 can defeat it. See [the path criterion](src/lean/Splitting/Walk.lean) (line 119) and [the sharp threshold](src/lean/Splitting/Erase.lean) (line 491).

Finally take [four free tags](possible-products.pdf#page=12). The coefficient lengths begin at two. The same evidence thus supports infinitely many products, all without a unit. This leaves a concrete question about which further laws every one of them obeys.

## Proof and computation

| Claim | Source | Scope and independent test |
|---|---|---|
| [Hidden unit](possible-products.pdf#page=2) | [hidden_unit](src/lean/Splitting/Device.lean) (line 314) | One pair of full families. The finite device control compares all six-bit projections. |
| [Opposite gaps](possible-products.pdf#page=4) | [inputs_iff](src/lean/Splitting/Names.lean) (line 184) | Three distinct local centers and nonloops. The endpoint test counts incidences. |
| [Classification](possible-products.pdf#page=6) | [panel_iff_rules](src/lean/Splitting/Fibres.lean) (line 280) | Two given panels. The finite program independently compares labelled forest equations. |
| [Possible lengths](possible-products.pdf#page=6) | [Constructor](src/python/reconstruct.py) · [arithmetic_iso_iff](src/lean/Splitting/Scale.lean) (line 66) | Packing and validation proved on paper. The Lean theorem compares two products. The constructor recreates 949 families at three coefficients apiece. |
| [Compatibility](possible-products.pdf#page=9) | [complete_rows](src/lean/Splitting/Glue.lean) (line 106) · [panel_anchored](src/lean/Splitting/Glue.lean) (line 76) | Complete rows on a fixed panel. The finite-period calculation has an extra restriction on the detector. |
| [Width](possible-products.pdf#page=12) | [exact_width](src/lean/Splitting/Ladder.lean) (line 347) · [unordered_threshold](src/lean/Splitting/Return.lean) (line 561) | The exact four-cell case and one family of obstructions. The full formula is proved in the paper. |

The [scope statement](possible-products.pdf#page=11) also separates the general detector count, cycle-space criterion, costs and omission proofs from the Lean results. The complete list has 789 declarations, including prerequisites. The checks cover the elaborated proof objects. The programs have separate tests.

The algebra comes from [Foundations](https://doi.org/10.5281/zenodo.25772448), Lemma 3.2, Theorems 5.1, 5.3, 5.5 and 7.7 and Corollary 5.6. [The Rules](https://doi.org/10.5281/zenodo.25793604) supplies the observation convention and triangle example. [Single-input tests](https://doi.org/10.5281/zenodo.25804788) concerns a different loss of names. For the classical balance criterion see [Zaslavsky, Theorem 2.1](https://arxiv.org/abs/1303.2770). The supplied proof modules and calculations are local to this series. No third-party binaries, fonts or proofs from external libraries are bundled.

## Reproduce the results

Open `dashboard.html` locally in a browser. Keep the PDFs beside it. Use [the requirements and evidence guide](tests/README.md) for Python 3.12, Chromium, Rust with Cargo and Lean 4.37.1. Run from this directory.

```bash
python3 -IB src/python/reconstruct.py 6 '[ [0,1,2,1,3,2] ]'
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command returns minimum 3. The second checks the eight stored tables with exact integer calculations. The quick run also rebuilds the [Rust controls](src/rust/README.md), compares fresh outputs and exercises the dashboard. It reports **FORMAL VERIFICATION SKIPPED**. The full command adds a clean build, axiom checks and both fresh Lean kernel replays. The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. For an installed environment append `--offline`.

Each run prints its evidence directory under `$XDG_CACHE_HOME/absolute-shtuka/possible-products/runs`, using `~/.cache` by default. Read `formal-verification.txt` with `stages.tsv`. Every PASS names the completed check, FAIL gives the diagnostic and log, and SKIP states the reason. A failure leaves partial evidence and exits nonzero.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.RA` — Rings and Algebras · `math.GR` — Group Theory
- **[MSC2020](https://msc2020.org/)** Primary `05C22` · Secondary `05C38`, `05C63`, `20F65`, `16B99`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/possible-products>\
**Website** <https://vasja34.github.io/preprints/math-SO/possible-products/>\
**DOI** <https://doi.org/10.5281/zenodo.25808241>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Splitting and Observation: Parity on Row Triples Reveals Which Multiplications Fit*. Research preprint, 2026. Codex provided AI assistance. Corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com), [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).

```bibtex
@misc{MoldavskyPossibleProducts2026,
  doi = {10.5281/zenodo.25808241},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {{Splitting and Observation: Parity on Row Triples Reveals Which Multiplications Fit}},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-SO/possible-products/},
  note = {Research preprint}
}
```
