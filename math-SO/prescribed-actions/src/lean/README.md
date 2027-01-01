# Machine-checked statements

**Website** <https://vasja34.github.io/preprints/math-SO/prescribed-actions/>

This project uses Lean 4.37.1 and its bundled libraries. [The index](results.csv) gives a page, source line, name, kind and import root for each declaration. The [scope in the paper](../../prescribed-actions.pdf#page=14) describes the assumptions. Run `bash src/verify_results.sh --lean --offline` at the article root. The [verifier](../../tests/lean/verify.py) checks the pinned inputs and declarations and the separate clean replays. See [the test instructions](../../tests/README.md) for tools and output locations.

`Splitting` includes coefficient identities, the cleared factor calculation, the three jets and conditional transport. Its 56 declarations contain 29 theorems. `Splitting.All` adds numerical bounds and small matrix tests, with 21 further declarations, 14 theorems. A shared theorem is counted once. None of the numerical inequalities supplies the graph hypotheses by itself. Transport needs the class maps and admissibility transfers. The uniform asymptotic realization, the component analysis and the general local module argument are written mathematics.
