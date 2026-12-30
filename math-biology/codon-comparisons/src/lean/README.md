# Mathematical scope of the two roots

**Website** <https://vasja34.github.io/preprints/math-biology/codon-comparisons/>

Begin with the [printed scope](../../codon-comparisons.pdf#page=10) and [proof index](results.csv). The second root imports the first.

| Root | Modules including imports | New declarations |
|---|---|---|
| [Codon](Codon.lean) | 4 | 10 theorems and 14 definitions |
| [Codon.All](Codon/All.lean) | 7 | 14 theorems and 4 definitions |

[Certificate](Codon/Certificate.lean) treats relations on a type. Equality of all predicates constant along observed agreements expresses the required connectivity. Separation accepts either orientation. A missed cut or missing separation constructs a fitting rival.

[Feedback](Codon/Feedback.lean) handles arbitrary adaptive choices on five alternatives with at most one exception per row. [Catalogue](Codon/Catalogue.lean) specializes it to IDs 1, 4, 6, 10 and 25. The 25 literals are packed in increasing ID order omitting IDs 11 and 28. Number letters A through Z from 1, use zero for star and put the first TCAG address at the low end in base 32. An indexed row repeats each answer at both endpoints. The zero mask is harmless in the lower bound. [Tests](../../tests/test_science.py) compare all packed digits to [the input](../python/tables.tsv). The returned index starts at zero. The number of distinct masks used along the displayed strategy is checked by branch inspection and computation.

[Partner](Codon/Partner.lean) treats a supplied involution and response. [Examples](Codon/Examples.lean) includes concrete witnesses from the printed tables. The graph counts, profile survey, loss tables, software, data transcription and biological interpretation remain outside the verified declarations.

From the article root run `bash src/verify_results.sh --lean`. Use [these prerequisites](../../tests/README.md). The toolchain is Lean 4.37.1. Mathlib is pinned at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with the transitive revisions in [lake-manifest.json](lake-manifest.json). Article modules are built in fresh storage. [The checker](../../tests/lean/verify.py) inspects inputs, diagnostics, exact declarations, type and value dependencies and the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. It runs `leanchecker --fresh` separately for both roots. [Deliberately invalid controls](../../tests/lean/negative_tests.py) live outside the proof library.
