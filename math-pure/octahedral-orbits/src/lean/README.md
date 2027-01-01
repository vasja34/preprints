# Formal statements

**Website** <https://vasja34.github.io/preprints/math-pure/octahedral-orbits/>

Run `bash src/verify_results.sh --lean` from the article directory. The toolchain is pinned to Lean 4.37.1 in [lean-toolchain](lean-toolchain). [lake-manifest.json](lake-manifest.json) pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records all other revisions. Lean and Mathlib are used under their upstream Apache 2.0 licences. Their source trees are external dependencies.

Start with [the classification](Klein/Family.lean), [the action predicates](Klein/Action.lean) and [the joint requests](Klein/Observation.lean). `RCLe` quantifies first over length and lists, then over sets of positions and only then over witnesses. `ExactThree` includes failure at two. `Realized` is existential. Use `pgl_s4` for an arbitrary stabilizer. [Hudson.lean](Klein/Hudson.lean) includes the fixed orders and both actions.

[results.csv](results.csv) contains the section, first page of that section, role, declaration name, kind, file, line and audit root for 653 declarations. They include intermediate definitions and elementary lemmas. This is not a count of independent discoveries. Read paths from the article directory.

The core import is [Klein](Klein.lean). [Klein.All](Klein/All.lean) also imports the [reader calculations](Klein/Reader.lean). The two roots are replayed separately. The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. Source checks, dependency traversal, altered-statement controls and kernel replays have separate records. Python, JavaScript, explanatory prose, the bibliography and historical attribution lie outside these formal claims. See the [verification guide](../../tests/README.md).

[Reader.lean](Klein/Reader.lean) exposes the actual equivariant map in Klein.Conjugates.coset_map and the six lifts, two ordered tuples and four witnesses in Klein.Family.explicit_config. The latter accepts every specialization of a valid quadratic configuration.
