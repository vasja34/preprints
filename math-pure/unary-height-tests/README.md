# [Can Yes-or-No Questions<br>Recover an Arithmetic Geometry?](unary-height-tests.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Could the second box say one extra yes?

Two sealed boxes, A and B, each hide a world of points. You can ask whether a chosen part is bigger than a number you name. The only answers are **yes** and **no**.

B promises to say yes whenever A says yes. If A says no, B is free to answer either way. Could B have more room somewhere?

### Try it with pocket money

You and a friend each have 100 coins in three pockets. Your friend claims to have at least as much as you in every matching pocket. Look at the first two pockets. What has to happen in the third?

| Pocket | You | Your friend |
|---|---:|---:|
| Left | 30 | 40 |
| Right | 50 | 50 |
| Back | 20 | 10 |

“More than 35 in the left pocket?” gives your friend an extra yes. Now ask “More than 15 in the back pocket?” You say yes. Your friend has to say no. **With the same total, any gain must cost something elsewhere.** Keeping every yes forces all three amounts to match.

### Where is the missing pocket in geometry?

Arrange sixteen marks in equal columns on each sheet. The shaded column is column zero. Which sheet has more than four columns? Now ask which has more than two marks in column zero. Will the same sheet win both times?

![Sixteen marks on each sheet. A has eight columns of two squares. B has four columns of four circles. The first column is shaded on each sheet.](visualizations/columns.svg)

| Ask about the same sixteen marks | A | B |
|---|---|---|
| More than four columns? | Yes | No |
| More than two marks in column zero? | No | Yes |

The total here is a product, **8 × 2 = 4 × 4**. Count doublings from one. Eight takes three doublings and two takes one. Four takes two. So **3 + 1 = 2 + 2**. These counts are logarithms. We have our pockets back. [Try the two-dot game](dashboard.html#question) and find the question that breaks the promise.

### What the paper proves

Nobody hands us a list of pockets. For each allowed construction we have to **write the other questions before either box answers**. Their measured sizes, called heights, then add up to the same total in both worlds. If B had a smaller height anywhere, a threshold between the two values would catch it saying no.

Under the paper’s assumptions, keeping every yes forces every answer to agree. There is one way to match the measured parts after rebuilding the systems on the points those parts reach. The worlds may still have different numbers of points. One broken promise disproves the proposed direction. Passing a short quiz leaves other questions open.

The precise result assumes two **internally minimal arithmetic Gaussian geometries**. It compares their measured submodules on the rebuilt carriers. The [recognition argument](dashboard.html#geometry) explains why the matches at different primes must fit together.

[Research PDF](unary-height-tests.pdf) · [Illustrated companion](unary-height-tests-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Build the sixteen marks on paper

Add four-bit strings modulo two. Let U be spanned by 1000 and 0100. On sheet A let V be spanned by 0100 and 0010. On B use V = U. Form (x, z) = (x, x + y) with x in U and y in V. Both sheets have sixteen pairs. **Can a single question separate them?** Count distinct z, then the possible x when z = 0. Check the [two squares](unary-height-tests-companion.pdf#page=5) only after predicting the counts.

For one output with c values the height is log₂(c)/4 − 1. A yes means height strictly above the threshold. Equality gives no. Start with k = 2 and ask at −1, −1/2, 0, 1/2, 1 in order.

| Input | Prediction to test | Exact observation | What it tells us |
|---|---|---|---|
| Read z first, ask at −1/2 | Equal totals should give equal answers | A has 8 values, B has 4. Heights −1/4 and −1/2 give yes and no | A to B fails at the second tick |
| Read x first instead | The refusal should persist | Four values on each sheet, then four over zero. Both heights are −1/2 on both sheets | This pair experiment now passes every grid |
| Ask for U + V from B to A | Five ticks should settle inclusion | The grid passes. After two bisections the cut on A rejects −3/4 by equality | A pass can miss failure of containment |

The two rows for z first have heights (−1/4, −3/4) and (−1/2, −1/2). Both sums are −1. The [pencil exercise](dashboard.html#compare) also works with scripts disabled. These planes illustrate a finite calculation. They supply no pair of distinct minimal arithmetic geometries.

## Construction algorithm

[Derivation](unary-height-tests.pdf#page=9) · [Construction Algorithm](unary-height-tests.pdf#page=10) · [Worked examples](unary-height-tests.pdf#page=28)

Choose a typed expression, a coordinate order and a resolution. The lists can be prepared before choosing the prime. Keep the hidden submodules covered. Split the output by reading one coordinate at a time and restricting the earlier ones to the fibre over zero. Call this list F. At each sum keep the matching inverse-image cut, and at each cut keep the sum. Trace the inputs back through the named forms and split these partners too. Call the second list G. Both lists can be written before seeing a single reply.

Let d and m count occurrences in F and G. Choose a nonnegative integer N bounding the absolute height of every entry in both lists on both sides. For a positive integer k, a grid of step 1/k from −N through N uses (d + m)(2Nk + 1) positions per side. A refusal gives its address. On a pass the first height minus the second lies in [−m/k, d/k]. The two sides of the estimate use different lists. A transfer is directional. Extra yeses on the receiving side are permitted.

[Predict the first refusal](dashboard.html#compare), change the reading order, then [enter your own planes](dashboard.html#planes). Use *Reset all* to return to the original experiment. From this directory run

```bash
python3 -IB src/python/demo.py marks --trace
python3 -IB src/python/demo.py marks --order zx
python3 -IB src/python/demo.py marks --word sum --a 2 --b 1
```

The last coordinate in the order is read first. Expect F1 at −1/2 among 30 positions per side, then the interval [−2, 1], then a two-round refusal on G1 at −3/4. The last command uses the original B as the first observer. The [program](src/python/demo.py) labels the first observer A. It does not take limits or construct a comparison of arbitrary given systems.

For a direct count on any sheet in the [plane editor](dashboard.html#planes), run `python3 -IB src/python/reference.py --planes 0010 0001` with your two generators. This complementary plane meets U only at zero. The second coordinate gives 16 × 1 and the first gives 4 × 4. [Compare all three cases](visualizations/README.md).

## Why it matters

If the rebuilt systems of two internally minimal inputs admit no compatible embedding in the proposed direction, a [finite witness](unary-height-tests.pdf#page=34) refutes transfer in that direction. A proposed containment has a [numerical test](unary-height-tests.pdf#page=13). Compute the excess of X + Y over Y. Zero excess detects containment. Reuse the lists for X + Y to bound the change in this excess without a second run. Finite intervals put a price on the uncertainty, even when they still contain zero.

One can also see exactly where the data run out. Take [extra depths one and two](unary-height-tests.pdf#page=27). Every marked question agrees and so do the ambient tests by every prime multiplier. At the prime p, multiplication by p² has kernel length one in the first system and two in the second. The original systems admit no embedding in either direction. [Try 2 and 4](dashboard.html#depth).

## What the shtuka contributes

Splitting an image and its zero fibre works for many measured systems. Each geometry supplies names with calibrated ranks and its own rational system shared across its primes. Specialization and reduction connect it to the local data. Calibration fixes the combined height of the lists on both sides. Without it, an increase in the first list need not force any loss on the second. The [gluing argument](unary-height-tests.pdf#page=18) forces the same rational map to work at every prime.

## What was known and what changes here

| Earlier result with exact citation | Added hypothesis, conclusion or explanation | Status and supporting passage |
|---|---|---|
| Moldavsky and Codex, [*Absolute Shtukas over Spec ℤ*](https://github.com/vasja34/preprints/blob/9820054b3c83d735004658afd6df16c484efe1ab/math-pure/absolute-shtuka/absolute-shtuka.pdf), Theorem 1.3, p. 3, [statement](src/lean/Comparisons.md) | Previously two-sided upper tests on related pairs after synchronized closure. Here one-sided positive answers to single finite expressions on two given minimal systems | Different recognition problem. [Definitions and target](unary-height-tests.pdf#page=6) |
| Moldavsky and Codex, [*Why One More Measurement Is Unavoidable with Lengths Alone*](https://github.com/vasja34/preprints/blob/9820054b3c83d735004658afd6df16c484efe1ab/math-pure/symplectic-tomography/symplectic-tomography.pdf), [Corollary 10.5, p. 17, statement and example](src/lean/Comparisons.md) | Two marked pairs in one geometry have equal marginal ranks. Their joint ranks 3/8 and 1/8 separate at 1/4. Here we compare two systems on common names | [Different inputs and units of cost](unary-height-tests.pdf#page=3). One bit here, one exact real rank there |
| Rodgers, [*An arithmetic system of measured subspaces*](https://doi.org/10.5281/zenodo.25220760), Lemma 7.2, (7.1) | Iterate the image and kernel calculation through the syntax. Keep the cost of each complementary occurrence | Earlier identity. [Finite bounds](unary-height-tests.pdf#page=12) derived here |
| Persistent Astra 6.3, [AP-006.13c](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/25a8bc6021bbf4c1998a56ade68a704a1ae6a9b1/research/intrinsic-comparison/one-row-linear-tests-for-independent-products.md), §§3–4, (9) | One-sided rigidity is already present for rational formula tables. We account for the two lists in the integral language and give asymmetric error and query bounds | Earlier mechanism. [Scope and hypotheses](unary-height-tests.pdf#page=3) |
| Persistent Astra 6.3, [AP-006.2 in J. Brox's repository](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/25a8bc6021bbf4c1998a56ade68a704a1ae6a9b1/research/intrinsic-comparison/geometry-from-prime-power-tests.md), §§1–3, 8 | On a common quotient, compare numerical weights with one-way unary lower cuts for two given systems | [Premises and directions](src/lean/Comparisons.md) · [Theorem 9.3](unary-height-tests.pdf#page=18) |
| Rodgers, [*A Common Arithmetic Geometry over the Integers*](https://doi.org/10.5281/zenodo.25282862), Proposition A210.1 and Theorem A210.2 | For signed integer shifts, compile recursive expressions to last-coordinate probes. Count the probes and describe what their transfer recovers at one prime | Earlier depth reduction. [Quantitative form](unary-height-tests.pdf#page=14) and [fixed-level dictionary](unary-height-tests.pdf#page=17) |
| Rodgers, [same work](https://doi.org/10.5281/zenodo.25282862), p. 3330, after Theorem A205.1 | A full product changes the local group size at one prime. A direct sum changes it at every prime while keeping each point in a mark | Earlier obstruction. [Covered minimal examples](unary-height-tests.pdf#page=27) |

The underlying witness, minimization, qualitative covered comparison and counterexamples are included with proofs. The paper treats them as results of the preceding development. Priority for a general recognition principle is unresolved. **Open** — do all internally minimal systems give the same answers?

## Technical abstract

Yes, on the covered parts of two given, internally minimal arithmetic Gaussian geometries. At each prime these parts consist of the points lying in some unary closed mark. If the second geometry keeps every yes of the first, all answers agree and a unique family of compatible maps matches the rebuilt submodule sorts. No correspondence of points is supplied.

Each question asks whether one output has strictly positive height. Its preparation may use many coordinates. We construct two finite lists for a chosen expression. The first measures its height. The second accounts for every possible gain. A grid of rational shifts bounds the error in both directions with different coefficients. The same answers bound the change in the length measuring failure of containment. For integral internal shifts at any fixed prime we give an explicit budget in last-coordinate tests modulo that prime.

Our exact criterion tests the full language at every prime. We justify passage to limits, give the scalar test for returning to the original systems when the first is balanced, and exhibit equal answers on fully covered systems with different point cardinalities.

**The main result is [Theorem 4.6 on page 8](unary-height-tests.pdf#page=8).**

1. [Pass every grid](unary-height-tests.pdf#page=12) for each fixed expression. Its height is forced. Sums then recover order and equality.
2. [Extend the matching](unary-height-tests.pdf#page=18) by limits. Use minimality to reach the required families and make the prime-by-prime comparisons compatible.
3. [Work on the covered groups](unary-height-tests.pdf#page=22). Sections against marks recover the ambient measurements there. The depth example explains why one cannot simply delete this rebuilding step.

The arithmetic and tensor foundations come from [Alpöge, Anonymous and Claude, readable edition edited by A. V. Sutherland](https://math.mit.edu/~drew/alpoge-anon-claude/). The distributed Lean sources include the ingredients used in the proof. Input 11.8 supplies the simultaneous witness for the examples. The conditional comparison of given systems does not require that existence proof. None of the earlier comparison conclusions is used as an added axiom.

## Proof and computation

| Printed claim | Source or Lean declaration | Extent checked and assumptions | Independent check |
|---|---|---|---|
| [Theorem 7.3](unary-height-tests.pdf#page=12) | [HeightTest.finite_comparison](src/lean/UnaryHeights/Finite/Estimate.lean) | Grid with common calibration, positive mesh and transfer on the stated schedule | [Independent fraction calculations](tests/test_protocol.py) |
| [Bisection in Theorem 7.3](unary-height-tests.pdf#page=12) | [HeightTest.Search.adaptive, budget and previously_yes](src/lean/UnaryHeights/Finite/Adaptive.lean) | Given the list identities, bracket every source entry between the chosen endpoints. Target entries need the lower bound. Every forwarded yes must transfer | [Dyadic brackets](tests/test_protocol.py) |
| [Theorem 8.3](unary-height-tests.pdf#page=15) | [HeightTest.FirstDepth.positions and comparison](src/lean/UnaryHeights/Finite/FirstDepth.lean) | Integer internal shifts, shared width w at least the syntactic width, one prime. The estimate requires k > 0 and transfer on this list | [Elimination and enumeration](tests/test_layers.py) |
| [Theorem 4.6](unary-height-tests.pdf#page=8) | [HeightTest.reconstruction](src/lean/UnaryHeights.lean) | Both systems minimal. The equivalence is on the rebuilds | [Definitions and audit](src/lean/README.md) |
| [Example 11.11](unary-height-tests.pdf#page=27) | [HeightTest.Depth.examples](src/lean/UnaryHeights/Observations/Examples.lean) | Same marked answers, different scalar data | [Cyclic groups](src/rust/README.md) |

[Proof addresses](src/lean/results.csv) · [Adapted files](tests/lean/sources.tsv) · [Source attribution](src/lean/Foundations/NOTICE) · [Apache licence for the foundations](src/lean/Foundations/LICENSE)

## Reproduce the results

Unpack the entire folder. Open [dashboard.html](dashboard.html) directly or start with the [companion](unary-height-tests-companion.pdf). No server or TeX installation is needed. The worked commands above use only Python. [Requirements, offline setup and logs](tests/README.md) cover Python 3.12, Chromium, Rust, Lean 4.37.1, Lake and the pinned dependencies.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command runs the calculations, source checks, browser and report tests. It skips proof compilation and kernel replay. The second also builds the article modules from sources, audits the proof dependencies and axioms, exercises rejection controls and replays both imports. For the formal checks alone use `bash src/verify_results.sh --lean`. The printed run directory contains `stages.tsv`, `formal-verification.txt` and supporting logs.

The [Rust controls](src/rust/README.md) and [independent Python calculations](src/python/reference.py) must agree exactly with 64,728 rows across eight tables. The kernel verifies the proofs of the formal statements. Independent mathematical review checks that these statements express the claims in the article.

## Subject classification

- **Primary Subject** `math.AG` — Algebraic Geometry
- **Secondary Subjects** `math.NT` — Number Theory · `math.RA` — Rings and Algebras
- **[MSC2020](https://msc2020.org/)** Primary `11G99` · Secondary `06C05`, `68V20`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/unary-height-tests>\
**Website** <https://vasja34.github.io/preprints/math-pure/unary-height-tests/>

Vadim Moldavsky and Codex GPT-6.3 Astra Max. *Can Yes-or-No Questions Recover an Arithmetic Geometry?* Research preprint, 2026. Includes *Where Did the Second Point Go?* and the accompanying code.

```bibtex
@misc{MoldavskyUnaryHeights2026,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Can Yes-or-No Questions Recover an Arithmetic Geometry?},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 21 December 2026. Codex provided AI assistance}
}
```

Codex provided AI assistance with research, writing, formalization and computation. For corrections, send the printed location, declaration or smallest reproducible input to [Vadim Moldavsky](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).
