# What is proved

**Website** <https://vasja34.github.io/preprints/math-biology/observed-together/>

Begin with the [printed scope](../../observed-together.pdf#page=11) and [proof index](results.csv). Every entry gives a printed location, role, exact name, kind, source line and audit target. The index covers 72 theorems and 21 definitions, once each. The second root imports the first.

| Root | Modules including imports in this project | Entries introduced at this stage |
|---|---|---|
| [Joint](Joint.lean) | 5 | 37 theorems and 19 definitions |
| [Joint.All](Joint/All.lean) | 8 | 35 theorems and 2 definitions |

[Cells](Joint/Cells.lean) gives integer overlap bounds, a contrast, a factorization test and the common-context argument for nonnegative integer actions with the stated laws. [Peeling](Joint/Peeling.lean) proves recovery on a checked order of all 64 addresses from exact endpoint histograms. [Queries](Joint/Queries.lean) and [Shift](Joint/Shift.lean) connect this result with the counts of single and paired replies. The object is a finite list of addresses below 64 modulo permutation, so multiplicities are arbitrary natural numbers. Starts of a pair are ordered. Their correct origin and the table are given.

[Catalogue](Joint/Catalogue.lean) provides 27 lower bounds without pairs, 12 further failures for one-pair choices and 81 successful orders. Each successful order is checked on the entire domain, including addresses of count zero. The printed theorem combines these results with retention of observations. [Worked](Joint/Worked.lean) covers particular deductions including a changed and an impossible report. In the packed table address zero is the low base-32 digit, the star is zero and A through Z are 1 through 26. [A test](../../tests/test_science.py) unpacks the coefficients and compares them with the text rows and browser data.

From the article root run `bash src/verify_results.sh --lean`. Use [these prerequisites](../../tests/README.md). The toolchain is Lean 4.37.1. Mathlib is pinned at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with the transitive revisions in [lake-manifest.json](lake-manifest.json). Article modules are built in fresh storage. [The checker](../../tests/lean/verify.py) inspects inputs, diagnostics, exact declarations, type and value dependencies and the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. It runs `leanchecker --fresh` separately for both roots. [Deliberately invalid controls](../../tests/lean/negative_tests.py) live outside the proof library.

The proof assumes the supplied literal functions. Their relation to the external [NCBI catalogue](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi) is a transcription question. The arbitrary-action extension, general cycle converse, extra histogram checks, complexity, programs, small population census and biological interpretation have no formal-verification claim. Read the [research paper](../../observed-together.pdf) for those arguments and limits.
