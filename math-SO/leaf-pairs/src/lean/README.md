**Website** <https://vasja34.github.io/preprints/math-SO/leaf-pairs/>

# What the kernel checks

The site address above is for deposit. Use the [local paper](../../leaf-pairs.pdf#page=7) and [index of 94 declarations](results.csv) offline. Each row gives the paper location, declaration, source line and audit root. The core has 47 theorems and the extension adds 11. Definitions are indexed separately by kind.

Write a depth as $H-f_i$. On a finite set of names, `mass` sums the integers $2^{f_i}$. A full root has mass $2^H$. A reading is the reverse level $H-h(i,j)$, so it preserves differences in absolute value. A leaf has reverse level $f_i$. The two children of a join one level higher are disjoint. The join prescribes both orders of every cross reading. Entries outside the cluster and on the diagonal carry no data. The paper explains how recursive joins represent unordered trees, with `child_block` identifying a fork from the readings. No graph-library isomorphism result is required by this formulation.

* [Dyadic](Canopy/Dyadic.lean) and [Trees](Canopy/Trees.lean) prove exact selection and realization.
* [Cut](Canopy/Cut.lean) finds a changed rectangle. [Witness](Canopy/Witness.lean) builds exact unit changes. [Core](Canopy/Core.lean) proves the separation equivalence and the antichain property.
* [Canopy](Canopy.lean) proves the Boolean test for symmetric loopless queries, distance conversion and the characterization of minimal supports. An empty set of anchor pairs passes.
* [Canopy.All](Canopy/All.lean) adds the cost theorem and finite examples. Put each nonnegative price in the strictly upper triangle, zero elsewhere. Feasibility is equivalent for each real budget. Finiteness gives the minimum. With no competitors no budget is feasible. The infinity notation in the paper expresses that convention.

From the reader directory run `bash src/verify_results.sh --lean --offline` after [preparing the tools](../../tests/README.md). The pinned Lean version is 4.37.1. The [manifest](lake-manifest.json) fixes Mathlib and its dependencies. The inspector checks declarations and their axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [negative controls](../../tests/lean/negative_tests.py) require deliberately false examples to be rejected. The two fresh kernel runs replay the article modules with the pinned dependencies. No kernel claim is made for the executable controls, the printed cost estimates or the translation to external graph data types.
