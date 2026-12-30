# A common reference for every later test

**Website** <https://vasja34.github.io/preprints/math-pure/one-tail/>

[OneTail](OneTail.lean) collects the research arguments. [OneTail.All](OneTail/All.lean) adds the [worked statements](OneTail/Examples.lean). The [index](results.csv) links each statement to the article and its source. The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json) are pinned. A lattice interface from the first preprint is included with its [ledger](Foundations/upstream.tsv), [notice](Foundations/NOTICE) and [licence](Foundations/LICENSE).

The index has 44 research declarations (40 theorems) and 13 further reader declarations (eight theorems).

* [Rank](OneTail/Rank.lean) proves the contraction and common-domain estimates in a complete rank lattice. The transfer identity assumes kernel ranks.
* [Witness](OneTail/Witness.lean) treats the constrained linear system over a field. A surviving vector lifts a scalar solution. A coordinate vanishes modulo an inactive subspace when its stipulated scalar consequence holds.
* [Grid](OneTail/Grid.lean) gives both cell estimates under supplied directed losses, flat masses and kernel identities. It telescopes the rounded scalar differences and sums a given one-sided charge per coordinate per cell. The construction of these cells and adapted bases is in the paper.
* [Ledger](OneTail/Ledger.lean) uses supplied increments and scalar chart estimates. [Bins](OneTail/Bins.lean) checks the potential identity, average comparison and one assignment bound.
* [Decision](OneTail/Decision.lean) proves the counting, scale and separation implications. The information inequality and continuous normal bounds are inputs. [Examples](OneTail/Examples.lean) checks count formulas and the changed table.

Neither the probability limit nor the existence of an absolute shtuka is asserted by the formal modules. The printed proof supplies the comparison and limiting arguments in the stated model.
