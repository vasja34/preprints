# What is proved

**Website** <https://vasja34.github.io/preprints/math-biology/overlapping-lookups/>

Begin with the [printed scope](../../overlapping-lookups.pdf#page=12) and [proof index](results.csv). Each entry gives the printed location, role, name, kind, source line and audit target. The second root imports the first.

| Root | Project modules including imports | Entries introduced |
|---|---|---|
| [Sliding](Sliding.lean) | 4 | 11 theorems and 10 definitions |
| [Sliding.All](Sliding/All.lean) | 7 | 15 theorems and 8 definitions |

[Local](Sliding/Local.lean) defines a finite interval on a stream, equality of replies, agreement of the shared base and the exchange property. [Splice](Sliding/Splice.lean) joins realizations for arbitrary lengths under those two conditions. [Code](Sliding/Code.lean) instantiates them on the standard table and proves the test by triples. Addresses are zero-based. The literal standard row packs the AAs letters in base 32 with the low digit first, 0 for stop and 1 through 26 for A through Z. Order the bases TCAG and vary the last position fastest. [The tests](../../tests/test_science.py) compare the digits with the text rows and browser bytes.

[Boundary](Sliding/Boundary.lean) bounds the number of distinct finite spellings with a common report by injecting their indices into eight values. It constructs all eight for each width n + 2. Equality outside the n + 4 input positions is irrelevant. [Worked](Sliding/Worked.lean) checks concrete replies, a gap, the single change to table 12 and the grouped hand inverse on every six-base input. The first argument of `rowStep` selects the relevant row.

From the article root run `bash src/verify_results.sh --lean`. Use [these prerequisites](../../tests/README.md). The toolchain is Lean 4.37.1. Mathlib is pinned at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with the transitive revisions in [lake-manifest.json](lake-manifest.json). Article modules are built in fresh storage. [The checker](../../tests/lean/verify.py) inspects inputs, diagnostics, exact declarations, type and value dependencies and the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. It runs `leanchecker --fresh` separately for both roots. [Deliberately invalid controls](../../tests/lean/negative_tests.py) live outside the proof library.

The [catalogue](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi) is external evidence for the supplied letters. The classification of optimal groups, entropy, source laws, catalogue counts, implementation and biological interpretation lie outside these Lean theorems.
