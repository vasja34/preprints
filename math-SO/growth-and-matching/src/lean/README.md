# Proofs and assumptions

**Website** <https://vasja34.github.io/preprints/math-SO/growth-and-matching/>

Open [the index](results.csv). Each row identifies the printed statement, PDF page, local role, Lean declaration, kind, source, line and audit target. The modules use Lean 4.37.1. The toolchain, Lake settings and all nine dependency revisions are pinned.

- [Trade](Matching/Trade.lean) proves permutation of both bags with independent integer factors, changes at each position, rigidity for a swapped pair, proportionality given cross-products, and an interval bound given its padding premises. Extend H at zero by its value at one.
- [Transfer](Matching/Transfer.lean) uses a real function D whose sum with the linear trend is monotone in the bracketing lemmas. The sign of a discrepancy is D minus A. The limit transfer uses a shared target, vanishing displacement and a supplied Lipschitz estimate. The family-level implication is abstract.
- [Example](Matching/Example.lean) adds two concrete product lists, the four binary pairs and separation by a tag. The pairs with an entry priced two are additional purchases in the text.

From the article root run `bash src/verify_results.sh --lean` or use the [complete instructions](../../tests/README.md). The two independent replay roots are `Matching` and `Matching.All`. Their 14 and 4 indexed theorems and two core definitions are distinct. The second closure imports the first. The replay checks generated declarations too. Its trusted logical axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

The source and type checks do not certify that the analytic estimates hold. The count-to-residual argument, construction of a fixed alphabet and schedules, the full inverse theorems and sampling appendix use the written proofs. A reversed sign, a hidden unsupported axiom, a missing module and other deliberate failures are tested separately in temporary files.
