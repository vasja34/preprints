# Formal results for copula intervals

**Website** <https://vasja34.github.io/preprints/math-pure/copula-intervals/>

The [declaration index](results.csv) gives the relevant printed statement, role, source and line. A row can identify a definition, a local implication or a complete special case. A reference to a theorem does not automatically cover all its quantifiers.

## Domains and endpoints

[`Prefix.RealCopula`](CopulaIntervals/Rounding.lean) is a real cumulative table on the finite square with the zero edges, both last margins and every rectangle inequality. No condition is imposed outside that square. Rows and columns of cells start at one. Prefix cuts start at zero. `Prefix.inward` starts from a real solution and enclosing integer bounds. The proof constructs the inward pair and checks the endpoint conditions. [`Coherent`](CopulaIntervals/Envelope.lean) requires attainment of both endpoints at each position. Different positions and the two extrema may use different solutions.

## Order seven

[`Seven`](CopulaIntervals/Seven.lean) uses integer numerators and an explicit doubled grid. There are separate proofs for [real competitors](CopulaIntervals/Real.lean), [permutation words](CopulaIntervals/Words.lean), [repairs](CopulaIntervals/Repairs.lean) and [the remaining parameters](CopulaIntervals/Closed.lean). [`OrderSeven.box_classification`](CopulaIntervals/Box.lean) assumes that the specified top table is enclosed and a permutation is excluded. It characterizes all real solutions under those assumptions. Reduction of a general first failure to this orientation and top uses the mathematical argument and the two independent enumerations in [the classification](../../copula-intervals.pdf#page=4). The finite exhaustion is outside the kernel proof. The [reader checks](CopulaIntervals/Reader.lean) distinguish raising 34 alone from also lowering 52.

## The actual board of order 54

1. [`Plans`](CopulaIntervals/Plans.lean) lists twelve words in pairs. [`Ranges`](CopulaIntervals/Ranges.lean) and [`Extrema`](CopulaIntervals/Extrema.lean) compute on this finite input. [`Boards`](CopulaIntervals/Boards.lean) relates the witnesses, integer bounds, attainment, width and rectangle inequalities. Check the declarations for all 55 × 55 cut positions.
2. [`Certificate`](CopulaIntervals/Certificate.lean) proves the two identities using empty rectangles. The proof applies to every real solution between the bounds. It never assumes a convex combination of the six plans. [`Dilation`](CopulaIntervals/Dilation.lean) proves both necessity and sufficiency of evenness at every positive integer scale k. `Whole` checks the margins, scaled containment and all rectangle inequalities for a genuine integer table.
3. [`Three`](CopulaIntervals/Three.lean) proves that every pair of the indicated triple can be integral and that the triple cannot. Separately, `Prefix.two_readings` rules out a fixed nonintegral integer linear combination of at most two readings under coherence. It does not assert simultaneous integrality of every pair on every coherent board.

The order-54 theorem begins with literal words. [A separate computation](../python/certificate.py) relates them to the illustrated drawing. The proof of the crossing [`integer_lift`](CopulaIntervals/Crossing.lean) concerns one joint distribution. [`Profiles`](CopulaIntervals/Profiles.lean) controls specified sums assuming each active term can reach one. Its abstract domain can be empty. The existence of a nonempty family comes from the printed construction. `Prefix.coherent_endpoints` assumes width at most one. It does not establish the width-two representation of Lemma 10.1. The global placement, arithmetic reductions, complexity, general scale theorem and [prescribed number of readings](../../copula-intervals.pdf#page=21) use the arguments in print. See [the precise boundary](../../copula-intervals.pdf#page=23).

## How to check the statements

Use `bash src/verify_results.sh --lean --offline` from the article directory with dependencies installed, or drop the offline switch for an initial setup. See the [requirements](../../tests/README.md). The toolchain is [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1). The [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and its dependencies. Those projects retain their own licences. No dependency sources or compiled objects are redistributed here.

Open [the core root](CopulaIntervals.lean) or [the complete root](CopulaIntervals/All.lean). The [inspection commands](../../tests/lean/Inspect.lean) and [exercise commands](../../tests/lean/InspectReader.lean) print full types or definitions and individual axiom dependencies. Compare them to the printed statement and hypotheses, using the indexed lines. The audit also traverses the larger closure of project declarations and checks the origin and type of the three permitted foundations. The driver requires a clean project build and a separate `leanchecker --fresh` run for each root. Source inspection alone is insufficient.
