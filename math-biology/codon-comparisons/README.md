# [Splitting and Observation: Four Adaptive Comparison Rows Identify<br>the Genetic Code Partition in a Catalogue of 25](codon-comparisons.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## A single comparison separates two pairs of codons

Imagine a standard genetic code table with every output name hidden. The person holding the key tells you that TGT and TGC agree, and that GAA and GAG agree. At first you can compare only codons that differ at one or two positions. Try drawing one loop around all four addresses. Then draw two separate loops. Predict which drawing the helper can rule out.

![The two equality links allow a merger until an added comparison shows that TGC differs from GAA.](visualizations/loops.svg)

Both guesses work. All four cross-pairs differ in three letters. The two loops exhaust the cysteine and glutamic acid codons, so comparing the other addresses cannot settle this gap. Now ask for TGC against GAA. Their outputs differ. One group fails and two survive.

[Illustrated companion](codon-comparisons-companion.pdf) · [Explore offline](dashboard.html) · [Research PDF](codon-comparisons.pdf) · [Proof index](src/lean/results.csv) · [Reproduce](tests/README.md)

## Local comparisons leave 254 possible groupings

Even 1152 comparisons at one or two changed nucleotide positions leave fourteen gaps. Only disjoint pairs of groups can merge. Counting these choices gives 254 explanations, including the standard one. The [pair count](codon-comparisons.pdf#page=5) shows how much is already certain. All 254 explanations agree on 1975 of 2016 pairs. Knowing that TAA is a stop identifies the entire stop group even before the other gaps are settled. Fourteen more individual comparisons force the full grouping.

With a promise that the answer is one of 25 catalogue groupings, a new design can identify it using six rows chosen in advance or four rows chosen in response to the answers. Each row compares the 32 pairs obtained by flipping the same chosen bits in every codon address. Names still require outside information.

## Try it on paper

Read the last letter in the order T, C, A, G. Pair T with A and C with G. Predict whether two codons that give cysteine also have the same output when the last base changes to its partner. Here C, W and * mean cysteine, tryptophan and the printed stop symbol.

| Table and prefix | Four outputs | Ordered pairs of responses | Types |
|---|---|---|---|
| 1 with TG | `CC*W` | `C* CW *C WC` | 4 |
| 4 with TG | `CCWW` | `CW CW WC WC` | 2 |

Read the first letter of a pair to obtain the present response. Exchange the letters to obtain the partner’s report. [Try two prefixes](dashboard.html#partner) in entry 4 or [calculate by hand](codon-comparisons-companion.pdf#page=4). The [site profiles](src/python/sites.csv) include the other two positions.

## Construction algorithm

The [derivation](codon-comparisons.pdf#page=3) shrinks agreement paths and uses negative replies to separate the resulting components. The [Construction Algorithm](codon-comparisons.pdf#page=4) gives the test, its stopping rule and the cost. The [local calculation](codon-comparisons.pdf#page=5) counts disjoint mergers.

For the [adaptive calculation](codon-comparisons.pdf#page=7), assign T, C, A and G the bit pairs 00, 01, 10 and 11. Flip the bits marked by a mask. Compare each address with its flipped partner and retain the 32 marks in address order. Only the candidates that reproduce the entire row survive. Entries 1 and 9 have equal totals for mask 1 and different eighth marks. Compare them in the [row chooser](dashboard.html#rows), then reset all experiments.

```bash
python3 -IB src/python/reference.py --demo 1
```

This prints masks 1, 2, 48 and 4, then `Representative 1`. To supply replies instead of using the simulator, run `python3 -IB src/python/reference.py --decode` and give one string of 32 zeros and ones per requested mask. The [branch table](src/python/tree.csv) gives checkable inputs. The hidden table is never passed to [decode](src/python/reference.py). All calculations are finite.

## Biological significance

In the standard table TGT and TGC both specify cysteine. A record containing just the amino acid succeeds perfectly at reporting the present output. Replace the last base by its partner, keeping TG fixed. TGT leads to TGA, a stop. TGC leads to TGG, tryptophan. The same record now hides a distinction the second lookup requires. In entry 4 both partners give tryptophan. The task and the table jointly determine which differences matter.

## Splitting and Observation separates three sources of information

- **The comparisons themselves.** Following the [biological foundation](https://github.com/vasja34/preprints/tree/main/math-biology/observed-together), retain every grouping that gives the observed replies. In the standard example the same local evidence permits between 17 and 21 groups. Supplying the number 21 independently selects the unique largest grouping. Using it to infer the number of amino acids would be circular.
- **The alternatives allowed in advance.** A design that identifies one of 25 catalogue groupings can miss an error outside the list. Without mask 44 the merger of the methionine and tryptophan groups in entry 1 goes undetected. A reader checking a proposed table needs a stronger guarantee.
- **The answers already received.** Try [row 1, then row 20](dashboard.html#rows) with sources 12 and 1 in turn. Row 20 separates the last two candidates in the first run and eliminates none of the six in the second. With the same catalogue and the same price per row, feedback saves two rows in the worst case.

The [research conclusions](codon-comparisons.pdf#page=10) and [worked explanation](codon-comparisons-companion.pdf#page=5) return to the opening cysteine example. These lookups use fixed printed outputs. Initiation, context-dependent translation and the origins of the biological alphabets remain outside the model.

## Earlier work and the present contribution

| Earlier work | Role here | Location |
|---|---|---|
| [NCBI, The Genetic Codes](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi), printed AAs lines | Supplied strings in DNA order, 27 entries and 25 equality partitions | [Input](src/python/tables.tsv) and [model](codon-comparisons.pdf#page=3) |
| [Liu and Mukherjee, PMLR 178, 2022](https://proceedings.mlr.press/v178/liu22a.html), pp. 167–181 | Partition learning by individual queries. We price target certificates and indexed rows in a prescribed catalogue | [Costs](codon-comparisons.pdf#page=3) |
| [Mathematics of Splitting and Observation](https://doi.org/10.5281/zenodo.25772448), Proposition 7.2 | Stability specialized to an involution, with an explicit minimal report | [Partner application](codon-comparisons.pdf#page=8) |

## Technical abstract

Two codons can specify the same amino acid and still give different outputs after a change at one position. Splitting and Observation lets us test which distinctions a record must retain. We reconstruct codon groups by comparing their outputs for equality. In the standard genetic code, all 1152 comparisons at one or two changed nucleotide positions leave 254 possible groupings. Yet these groupings agree on 1975 of the 2016 codon pairs. Knowing independently that there are 21 groups selects just one. Otherwise the standard grouping requires fourteen more comparisons. Next we identify a grouping from a catalogue of 25. Each query uses one nonzero XOR mask on six-bit codon addresses and returns 32 indexed comparisons. Six queries are necessary and sufficient when chosen in advance. Choosing each query after seeing the earlier answers reduces the worst case to four. Five catalogue entries explain why three cannot suffice. Finally, for a known table we construct the smallest report that preserves both the current output and the ability to compute the report of a specified partner.

**The main result is [Theorem 9.2](codon-comparisons.pdf#page=7).** The [strategy](src/python/tree.csv) succeeds in at most four rounds. Among five witnesses each majority reply excludes at most one. [Try the exceptional masks](src/python/hard.csv).

## Proof and computation

| Printed claim | Source or declaration | Scope and separate check |
|---|---|---|
| [Theorem 7.1](codon-comparisons.pdf#page=4) | [certificate](src/lean/Codon/Certificate.lean) | Arbitrary equivalence, observed cuts and separations. The individual count is a written argument. |
| [Theorem 9.2](codon-comparisons.pdf#page=7) | [obstruction and read_all](src/lean/Codon/Catalogue.lean), [three_fail](src/lean/Codon/Feedback.lean) | Any three adaptive choices fail on the hard five. The finite decoder returns each representative. Inspect its branches for the number of rows. Rust solves the minimax recursion. |
| [Theorem 10.1](codon-comparisons.pdf#page=8) | [coarsest](src/lean/Codon/Partner.lean), [examples](src/lean/Codon/Examples.lean) | Given involution, coarseness, reversal and path witnesses. General edge count in print. |
| [Proposition 9.1](codon-comparisons.pdf#page=6) and [census](src/python/census.csv) | [Python](src/python/reference.py), [Rust](src/rust/src/lib.rs) | Independent finite calculations on the same input. [Reduced lists](src/python/choices.csv), [prices](src/python/costs.csv) and [loss](src/python/loss.csv) are outside the formal proofs. |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. No server or external script is needed. The [test guide](tests/README.md) lists prerequisites and logs. The [Lean guide](src/lean/README.md) describes the two fresh kernel checks and the [Rust guide](src/rust/README.md) the independent finite comparison.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command skips proof compilation and replay. The second runs all stages. The terminal report is saved as `formal-verification.txt` in the printed run directory beside `stages.tsv`. PASS records a completed check. For FAIL inspect its diagnostic and log. A failure returns nonzero and preserves the partial report. SKIP identifies a mode or missing prerequisite. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms. The [index](src/lean/results.csv) gives the actual source lines. No implementation, empirical study or general biological law is certified by these checks.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.IT` — Information Theory · `cs.DS` — Data Structures and Algorithms
- **[MSC2020](https://msc2020.org/)** Primary `05C15` · Secondary `05C70`, `68Q32`, `92D10`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-biology/codon-comparisons>\
**Website** <https://vasja34.github.io/preprints/math-biology/codon-comparisons/>\
**DOI** <https://doi.org/10.5281/zenodo.25809991>

Moldavsky, Vadim, with Codex GPT-6.3 Astra Max. *Splitting and Observation: Four Adaptive Comparison Rows Identify the Genetic Code Partition in a Catalogue of 25*. Research preprint, 2026. Codex provided AI assistance.

```bibtex
@misc{moldavsky2026comparisons,
  doi = {10.5281/zenodo.25809991},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {Splitting and Observation: Four Adaptive Comparison Rows Identify the Genetic Code Partition in a Catalogue of 25},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-biology/codon-comparisons/},
  note = {Research preprint}
}
```

For corrections please send the page or file, the input and the conflicting answer to [Vadim Moldavsky](mailto:vajsa34@gmail.com). All examples are original illustrations. The factual table rows follow the [NCBI catalogue](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi) and should be read with the [NLM copyright notice](https://www.nlm.nih.gov/copyright.html). The cited studies and software retain their respective rights and licences.
