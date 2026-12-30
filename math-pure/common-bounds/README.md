# [One Sharp Probability Can Determine an Entire Copula —<br>Three Stability Exponents for a Least Separately Concave Majorant](common-bounds.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Two races, one missing list of names

The same runners enter two races. Someone erases their names. You can still ask how many runners made the first half of both lists, or the first quarter of one and the first half of the other. Imagine the lists as continuous ranks between zero and one. One rule survived. For every fraction t, at most t² of the runners made the first fraction t of both lists.

You need a page of probabilities that covers **every** allowed pairing. Each entry must be high enough for the two cuts written next to it. The page itself has to be a possible joint distribution of uniform ranks. As you move one cut in equal steps, holding the other still, the successive gains must never increase.

At two half cuts you get the smallest possible entry. Can a second legal page tie you here but disagree somewhere else? Predict what changes if both cuts move to the first sixteenth.

![The center lies in a shaded square. Solid diagonal corners belong to it, but the two hollow corners give no information. Outside the square many optimal pages tie.](visualizations/opening.svg)

At the center there is just **one** page. Here is a step you can try. Measure extra probability above the least page in the same tiny units everywhere. Suppose the entry at (7/16, 9/16) has nine extra units. On the shaded square the least page follows straight lines. The extra amount therefore lies above its chords. Move horizontally to 8/16, a third of the way towards 10/16. At least six units survive. Move vertically to 8/16, a third of the way towards 6/16. At least four survive. So a page with no extra probability at the center cannot have those nine units.

The same argument reaches every point of the square. Outside it the least page bends. To reach the rest of the page one must use the slopes at the joins. At the first sixteenth even an exact minimum leaves infinitely many pages. The erased names still cannot be recovered.

[Research PDF](common-bounds.pdf) · [Illustrated companion](common-bounds-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## What we found

A single upper model for a family of rank distributions can cost much more than any one event suggests. At two sixteenth cuts the bound rises from one to five chances in 256. At two half cuts attaining the exact minimum determines every entry of the upper model. We locate all tests with this property and measure how a small error spreads. The answer depends on where the test sits. The original distribution can still vary.

## Try it on paper

Use 1/256 as one unit. Every input allows at most one unit at the two sixteenth cuts. At unequal cuts (1/4, 1/16) a pairing can attain 16 units. A straight line from zero forces at least four at the target. Will four do?

| Move | Forced value in units | Reason |
|---|---|---|
| (1/64, 1/8) | 4 | Another allowed pairing fills the smaller group |
| (1/64, 1/16) | at least 2 | Halfway from zero |
| (1/16, 1/16) | at least 24/5 | One fifth of the way from the new 2 towards 16 |
| Same target, every constraint | exactly 5 at the minimum | The [closed formula](common-bounds.pdf#page=15) attains the lower bound |

Move both target cuts to 1/4 and use 1/16 as one unit. One contact forces 2, two force 16/7 and the limit is 7/3. Try [two contacts](dashboard.html#contacts) and [follow the two moves on paper](common-bounds-companion.pdf#page=4). The [construction](common-bounds.pdf#page=7) must work at every pair at once. Simply taking the largest attainable answer separately at each pair can give a rectangle of mass −3/16.

## The price of using one law

Two different questions have different answers. Keep the same family of pairings in both. Measure probabilities in units of 1/256.

**Ask for two bounds on one page.** Remove both straight-line rules. At the sixteenth and quarter the two largest input entries are 1 and 16. But the two mixed entries of an upper page must each be 16. Writing 1 and 16 on its diagonal would give the intervening square a mass of 1 + 16 − 32 = −15. The two diagonal entries must rise by at least 15 units in total. You can add all 15 to either entry, or split them in any proportion. Adding 7.5 to each minimizes the larger increase. [Try the two promises](dashboard.html#prices) · [Build the page](common-bounds-companion.pdf#page=7) · [Proof for any chain with the required contacts](common-bounds.pdf#page=23)

**Ask only for the sixteenth.** One upper page can preserve the original 1. Impose the straight-line rule horizontally and the minimum becomes 32/7. Impose it vertically as well and the minimum becomes 5. These correspond to probabilities 1/256, 1/56 and 5/256. The two increases account for 25/28 and 3/28 of the difference. [Exact formulas](common-bounds.pdf#page=24)

The allowances measure the loss in a guarantee. They are neither extra observed runners nor a probability assigned to the union of the events.

## Why it matters

A researcher who needs a bound for every pair of thresholds can now tell when to trust a single calibration measurement. At the solid corners an error can spread much further than at the center. At either hollow corner all covers already fill the smaller group. Even a perfect measurement there cannot tell them apart. Conversely, if a whole least surface is known for a convex ceiling, the [shortest contacts](common-bounds.pdf#page=10) recover the constraint that produced it.

## What the shtuka contributes

The Absolute Shtuka project supplied the question of what different threshold observations permit jointly. In this problem the compatibility conditions are the rectangle inequalities and separate concavity. The proofs use probability and real analysis. No shtuka axiom or assumption that this language is indispensable enters the results.

## What was known and what changes here

| Earlier result | What needs to be proved here |
|---|---|
| [Tankov, Proposition 1](https://arxiv.org/abs/1004.4153v2) gives the upper copula at one prescribed value. | [Adjacent square tests](common-bounds.pdf#page=23) suffice for a chain with both mixed contacts forced. Disjoint intervals allow the minimum of the one-point bounds. |
| [Kokol Bukovšek, Mojškerc and Stopar, Remark 3.2 and Theorems 3.3, 3.6](https://arxiv.org/abs/2308.02220v2) give the exact pointwise upper bound with a fixed diagonal, including the earlier unimodal case. | The [starting surface](common-bounds.pdf#page=6) uses this bound. The [first horizontal step](common-bounds.pdf#page=9) must produce nonnegative rectangle masses for the ceiling problem. |
| [Siburg, Theorem 3.3](https://arxiv.org/abs/2610.35340v1) handles a one-coordinate majorant for a single copula. | Iteration for a family starts from a surface that can fail to be a copula. We obtain one least law for both coordinates, then [test uniqueness at a point](common-bounds.pdf#page=16). |
| [Orenday Lares and Rockel, Lemma 5.1](https://arxiv.org/abs/2606.30033v2) study completion given a median section. | Here a single value at the minimum can force the entire covering law, with [matching losses](common-bounds.pdf#page=20) for approximate data. |

The [literature discussion](common-bounds.pdf#page=2) separates these ingredients from the claims proved here. Priority remains unresolved. One [open question](common-bounds.pdf#page=35) asks how the error constants behave as a test approaches a hollow corner.

## Technical abstract

One sharp joint probability can identify a copula covering a family of rank distributions. We compute the least separately concave copula dominating all copulas with $C(t,t)\le t^2$ for every $t$. At $t=1/16$ the minima for covering copulas with concavity imposed in zero, one or both coordinates are $1/256$, $1/56$ and $5/256$, respectively. Even without concavity, one covering copula must add at least $15/256$ in total to the individual bounds at $1/16$ and $1/4$. Every split of this cost is attainable. With both requirements, sharpness at one point identifies the cover exactly on $[3/8,5/8]^2$ minus its two off-diagonal corners. Elsewhere a continuum of affinely independent covers attains the minimum. An excess of at most $\varepsilon$ at a fixed identifying point permits worst uniform error of order $\varepsilon^{2/3}$ in the interior, $\varepsilon^{1/3}$ on an open edge and $\varepsilon^{2/9}$ at a diagonal corner. For convex ceilings we construct a least cover, recover the ceiling from its contacts and obtain minimax reconstruction error asymptotic to $\sqrt{\varepsilon}/2$ under uniform noise $\varepsilon$. For arbitrary families, a uniform directional criterion characterizes attainable lower tails.

**[Theorem 10.2](common-bounds.pdf#page=16)** is the one-point test. First [construct the least law](common-bounds.pdf#page=5) and [solve the quadratic case](common-bounds.pdf#page=15). Then [propagate excess](common-bounds.pdf#page=19) through the central square and past its edges. Finally [match the changes at opposite ends](common-bounds.pdf#page=20). For a general nonconvex ceiling even [existence can fail](common-bounds.pdf#page=24).

## Proof and computation

| Printed claim | Lean entry point under `CommonBounds` | Scope |
|---|---|---|
| [Least law](common-bounds.pdf#page=5) | [`Tent.least_separate`](src/lean/CommonBounds/Ceiling.lean) | Convex admissible ceiling, arbitrary separately concave covering functions as comparators |
| [Quadratic prices](common-bounds.pdf#page=15) | [`sixteenth_value` and `centre_value`](src/lean/CommonBounds/Global.lean) | Explicit formula on the unit square |
| [Identifying cuts](common-bounds.pdf#page=16) | [`identifies_iff`](src/lean/CommonBounds/Aliases.lean), [`sharp_orders`](src/lean/CommonBounds/Observation.lean) | All shaped copula covers, fixed test, global loss |
| [Joint cost](common-bounds.pdf#page=24) | [`Price.chain_iff`](src/lean/CommonBounds/PriceChain.lean), [`Price.every_split`](src/lean/CommonBounds/TwoPrices.lean) | The entire input family and all covering inequalities, without shape constraints |
| [Price of concavity](common-bounds.pdf#page=24) | [`Price.three_minima`](src/lean/CommonBounds/ThreePrices.lean) | Three nested classes of covers, one score |
| [Common tail](common-bounds.pdf#page=25) | [`common_tail`](src/lean/CommonBounds/Uniform.lean) | One cover for a whole nonempty family, uniform small-cut condition |
| [Noisy inverse](common-bounds.pdf#page=12) | [`recovery_limit`](src/lean/CommonBounds/Reconstruct.lean) | Worst-case noise over a surface, distinct from estimating one cut with finite queries |

The [formal guide](src/lean/README.md) and [index](src/lean/results.csv) distinguish auxiliary definitions and steps from the conclusions. Mathematical proofs are given in the paper. The finite implementations use independent row algorithms and share no third-party numerical libraries. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) is an external dependency under [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/LICENSE).

## Reproduce the results

Extract the folder before opening [dashboard.html](dashboard.html). From the article root, with the [required tools](tests/README.md), run

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command recalculates the examples. The [Rust comparison](src/rust/README.md) checks all 522 records exactly. Quick mode includes that comparison and offline browser tests. It reports formal verification as **SKIPPED**. The full command builds the article proofs and performs two fresh kernel replays. Add `--offline` to require locally available dependencies.

The first line names a new directory under `$XDG_CACHE_HOME/absolute-shtuka/common-bounds/runs` with `$HOME/.cache` as the default cache. Inspect `formal-verification.txt` beside `stages.tsv`. A PASS names its completed check. A FAIL gives a diagnosis and log, preserves the partial report and returns a nonzero exit. A SKIP identifies its mode or missing prerequisite. Only `propext`, `Classical.choice` and `Quot.sound` are allowed foundations. The replay covers the indexed statements. It cannot establish priority or the accuracy of a real-world data promise.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.ST` — Statistics Theory · `math.CA` — Classical Analysis and ODEs
- **[MSC2020](https://msc2020.org/)** Primary `60E05` · Secondary `60E15`, `62H05`, `26B25`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/common-bounds>\
**Website** <https://vasja34.github.io/preprints/math-pure/common-bounds/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *One Sharp Probability Can Determine an Entire Copula — Three Stability Exponents for a Least Separately Concave Majorant*. Research manuscript, 29 December 2026. Codex provided AI assistance. Send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) · [ORCID](https://orcid.org/0009-0003-6223-4785).

```bibtex
@misc{Moldavsky2026CommonBounds,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {{One Sharp Probability Can Determine an Entire Copula --- Three Stability Exponents for a Least Separately Concave Majorant}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research manuscript. Codex provided AI assistance}
}
```
