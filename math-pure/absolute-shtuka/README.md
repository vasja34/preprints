# [Absolute Shtukas over Spec ℤ<br>Which Data Determine the Object?](absolute-shtuka.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## What can the first two tests miss?

A friend hides two stacks of paper, one in box A and one in box B. You have a notebook full of tests for comparing their heights. If the boxes give the same answer on every page, **must the stacks be equally tall?**

Try the game with the lids off. A has two sheets and B has four. Each time you multiply by 3, you can mark one more sheet in each stack. You can only mark a sheet once. A test starts with fresh stacks and reports how many sheets you marked.

- **×3** marks one sheet in each stack.
- **×9** means ×3 twice. Both boxes report two.
- **×27** means ×3 three times. Predict the two answers before looking down.

![At times 9 both stacks have two marked layers. At times 27 A stays at two and B reaches three.](visualizations/layers.svg)

A stops at two. B reaches three. [Try ×81 in the two notebooks](dashboard.html#object). Would seeing the answer four tell you that B has exactly four sheets? What would a stack of five have said?

### Could a longer list settle it?

Give me any finite list of nonzero integer multipliers first. If the deepest test reaches ten sheets, I can give one box ten and the other eleven. Both pass every test on the list. You can always catch **this pair** with one more step. You can never prepare a finite list of these multipliers that catches **every pair**.

Why use 3? Divide 3, 9 and 27 by 3 and keep just the remainders. All you see is zero. The stacks remember how many times you could divide by 3. The paper connects one such view at each prime, 2, 3, 5, 7 and so on, into one mathematical object, an *absolute shtuka*.

The surprise is that even these connections leave room for infinitely many different objects. They can agree on every prescribed rank test after taking remainders and on any finite list of nonzero integer multipliers you chose in advance at each prime.

There is a way forward. Ask how much bigger one marked part is than another, using ever finer thresholds. Under the paper’s assumptions, if all these comparisons agree in both directions, there is exactly one way to match the marked parts and their relationships. Even then, the two worlds can contain different numbers of individual points.

[Research paper](absolute-shtuka.pdf) · [Illustrated companion](absolute-shtuka-companion.pdf) · [Offline experiments](dashboard.html) · [Proof index](src/lean/results.csv) · [Build instructions](tests/README.md)

## What the boxes measure

At the prime 3, the marked sheets count how much of the system multiplication sends to zero. Mathematicians call that part the **kernel**. The last two columns measure how much of the output is missed.

| Multiplier | Kernel in A | Kernel in B | Image codimension in A | Image codimension in B |
|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 2 | 2 |
| 9 | 2 | 2 | 4 | 4 |
| **27** | **2** | **3** | **5** | **6** |
| 81 | 2 | 4 | 6 | 8 |

The two tests start in different places. A rank is read on a subspace already selected by reduction. Taking the full inverse image of zero asks which vectors of the *whole local module* a multiplier can kill. The hidden depths of A and B are two and four.

**Try a different pair.** Set [Test a tower](dashboard.html#depth) to prime 3 and depths 2 and 3. At 27 the kernel pair is still $(2,3)$. At 81 it stays $(2,3)$ while the original pair reaches $(2,4)$. The third power can empty a tower three layers deep without telling you that it has just run out. The [threshold experiment](dashboard.html#insight) uses two new laboratories with fractional weights $1/2$ and $5/8$.

**Try a different measurement.** In [two torsion-free models at three](dashboard.html#origin-test), tripling misses one unit on each distinguished origin lattice. Does that determine how much it misses on the two whole modules? Predict both values, then [check the calculation](absolute-shtuka.pdf#page=21). The [width formula](src/lean/AbsoluteShtuka/Profiles/FreeProfiles.lean) applies to weights from 0 through 1.

## How to build Ω, step by step

[Chapter 5 of the companion](absolute-shtuka-companion.pdf#page=6) follows a single piece of weight $1/2$ from a card to a numerical absolute shtuka. [Follow the six steps offline](dashboard.html#build-omega) or start with the question that interests you.

| Step | What to look for |
|---|---|
| [1 · Add two halves](absolute-shtuka-companion.pdf#page=6) | Why can two pieces of weight $1/2$ have a sum of weight $3/4$? |
| [2 · Build a three-letter card](absolute-shtuka-companion.pdf#page=7) | [Refine the ruler](dashboard.html#thirds) to see why exact thirds need a limit. |
| [3 · Construct one rational space](absolute-shtuka-companion.pdf#page=8) | Why do the copies share their inputs, and why do their squared scales add to one? |
| [4 · Work at each prime](absolute-shtuka-companion.pdf#page=9) | Tripling the local half misses half a layer. Tripling its reduction gives zero. |
| [5 · Realize Frobenius](absolute-shtuka-companion.pdf#page=10) | Starting from $\Omega_0$, shift a vector while keeping the entire reduced piece fixed. |
| [6 · Obtain $\Omega$](absolute-shtuka-companion.pdf#page=11) | Two restrictions keep the required local families. What freedom remains in the surrounding module? |

**Follow one construction from start to finish.** Read [§6, the derivation](absolute-shtuka.pdf#page=10), then keep [§7, the construction algorithm](absolute-shtuka.pdf#page=10) open beside [the construction in Lean](src/lean/AbsoluteShtuka/Construction/Assembly.lean). Continue with [the change of carrier](absolute-shtuka.pdf#page=11) and [a finite experiment](absolute-shtuka.pdf#page=12). Give [the two towers](dashboard.html#probe-list) the tests 2, 3 and 18 at the prime 3. Decide what 27 will reveal. Then add 27 to the design and build a fresh pair. What moves, and what stays fixed?

The finite examples illustrate individual steps. The construction uses existence theorems and infinite limits. The research paper gives the [rational construction](absolute-shtuka.pdf#page=30), [assembly at all primes](absolute-shtuka.pdf#page=32) and [shift and local restrictions](absolute-shtuka.pdf#page=16).

## What determines what?

**The negative result.** Fix a presentation satisfying the conditions in §10.1. Choose any finite list of extra nonzero integer multipliers at each prime, with no common size bound. The list may even be different at every prime. A continuum of realizations still agree on these readings, on all prime multipliers and on all the reduction ranks. Their closed local systems are isomorphic. For each distinct pair in this family there is a prime where no finite chain of measured full local maps connects them. Each step must preserve zero, the whole module, sums, intersections, matrix images, full inverse images and the one-coordinate indices. See [Theorem 1.2](absolute-shtuka.pdf#page=3).

For a multiplier $a\ne0$, count the factors of $p$ in it, calling the count $v$. At depth $h(p)$ the two readings are

$$K=\min(v,h(p)),\qquad I=v+K.$$

The finite summand contributes $(K,K)$. A uniquely divisible base contributes $(0,0)$, while the base in [Example 12.2](absolute-shtuka.pdf#page=22) contributes $(0,v)$. At depth 2 and multiplier 27 these choices give $(2,2)$ and $(2,5)$ respectively. Adding a test before choosing depths keeps the second convention throughout.

At each prime start at $1$ and increase to the largest valuation on the list if it exceeds $1$. Call the result $b_p$. This rule also covers an empty list. Either depth $b_p$ or $b_p+1$ fits all the readings. Allowing an independent binary choice at each of the infinitely many primes gives the continuum. The next power $p^{b_p+1}$ reveals the choice.

**How much ambiguity remains?** Now keep a positive depth profile fixed. A prime is unresolved if no tested valuation exceeds the depth there. With no unresolved primes the profile is unique. With a nonempty finite set of them, even just one prime, there are countably infinitely many matching profiles. With infinitely many there is a continuum. [Proposition 12.3](absolute-shtuka.pdf#page=23) counts profiles in this family. The order of choices matters. A single carefully chosen power at each prime can pin down the given profile.

**The positive result.** Fix the Frobenius action on subspaces in each presentation once, as in [the pairing rules](absolute-shtuka.pdf#page=24). Use those same actions in the tests and in the isomorphism. Pair corresponding constructions with matching labels and include the stipulated limits. For nested submodules $Y\subseteq X$ in one output coordinate, ask if the directed index of $X$ over $Y$ is strictly smaller than $m/2^n$. Under the generation, internal minimality, Frobenius and rigidity hypotheses of §10.1, agreement on *every* such test in all three systems is equivalent to a unique marked isomorphism on distinguished submodules of every finite arity. [Theorem 1.3](absolute-shtuka.pdf#page=3) is a comparison criterion. Inputs can involve arbitrary finite powers, real parameters, full inverse images and limits. The theorem does not assert that any finite experiment classifies presentations.

**The boundary.** A marked submodule system need not determine how many individual vectors there are. Replace the special carrier $W$ by all functions $W\to W$, and impose each old subspace condition at every input. All marked observations survive. Cantor’s argument rules out even a surjection from the old carrier onto the new one at any prime. See [Theorem 1.4](absolute-shtuka.pdf#page=3) and [its proof](absolute-shtuka.pdf#page=26).

**Three special-fibre maps.** A [cover](absolute-shtuka.pdf#page=15) is onto in each arity and allows relabelling. A strict map keeps the original marks and actions and is onto. A marked embedding preserves the same labels and actions without requiring surjectivity. [Proposition 10.4](absolute-shtuka.pdf#page=19) identifies the generated image from a fixed source over a compatible base. None of these definitions substitutes for the measured full local maps used above.

## Why an absolute shtuka matters

At a single prime it is easy to imagine a stack of layers hidden below a reduction. The mathematical cost is keeping **one** rational system and its specializations at **every** prime, the Frobenius rank law and the shared weighted bound when the stack is inserted. Every prescribed reduction is kept. The readings on the new full modules agree **among the new systems** for the chosen tests. They need not agree with the old full-module readings.

A one-column calculation shows the coupling. Adjoin the column 6 to a marked half. It costs half a layer at 2 and half a layer at 3. Weighted by the natural logarithms of the primes this gives $\frac12\log 6$. Using 12 adds only $\frac12\log 2$. A single allocation has to control the entire sum.

## A route through the paper

| To understand… | Read | Try |
|---|---|---|
| The rational, local and special systems | §§1–5 | [Two notebooks](dashboard.html#object) |
| How to derive and carry out the construction | [§6](absolute-shtuka.pdf#page=10) and [§7](absolute-shtuka.pdf#page=10) | [Build Ω](dashboard.html#build-omega) and [test a list](dashboard.html#probe-list) |
| A dimension of exactly one half | §8, Theorem 8.1 | [Move the cut](dashboard.html#cut) and [compare overlaps](dashboard.html#overlap) |
| Why the reduction test fixes the input | §§8–10 | [Square a row](dashboard.html#field) |
| Why a continuum remains after imposing minimality | §§11–12 | [Vary the depth](dashboard.html#depth) |
| How one coordinate suffices | §§13–14 | [Separate 1/2 from 5/8](dashboard.html#insight) |
| What remains on the intrinsic carrier | §§15–16 | [Trace and division in Lean](src/lean/AbsoluteShtuka/Realization/Inside.lean) |
| How one witness works simultaneously at all primes | Appendices A–C | [Construction](src/lean/AbsoluteShtuka/Construction/Assembly.lean) |

The numerical definition and prior existence result come from [ULAM.AI, Definitions 5.2–5.3 and Theorem 5.6(iii)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf). The construction of $\Omega_0$ uses [earlier formal results of Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/). A stream construction and restriction give $\Omega$, the starting presentation for the inverse problem. The half is a measured dimension of an infinite-dimensional space.

**Relation to earlier results.** [Rodgers, Appendix A210, pp. 3347–3350](https://www.everythingequation.com/publications/research-editions/common-arithmetic-integers.pdf#page=3347) studies integral tests on marked inputs at every positive integer depth. Different ambient groups are allowed. In Theorem 1.2 the difference is on the full module. Rodgers’s [Appendix A13](https://www.everythingequation.com/publications/research-editions/common-arithmetic-integers.pdf#page=310) already uses increasing local depths. Here [Proposition 11.5](absolute-shtuka.pdf#page=21) explains why the original measured closed system survives the change of module and both restrictions to restore minimality.

The local projection identity in [equation (13.1)](absolute-shtuka.pdf#page=25) is a case of [Rodgers, Lemma 7.2, (7.1)](https://www.everythingequation.com/research/measured-subspaces/section-7). The recognition proof uses this splitting in all three systems, then shows that the pairing covers every distinguished piece on both sides and gives each piece exactly one partner. [The order-based inverse problem in §11.2](https://www.everythingequation.com/publications/research-editions/common-integral-images.pdf#page=26) and the [finite prime-power formulation](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/021f35d104066a2a38cf4b67dd5aedc7244d8f27/research/intrinsic-comparison/geometry-from-prime-power-tests.md) use different observation sets. Our positive statement uses the full synchronized closure. It does not claim the fewest possible tests. The [bibliography](absolute-shtuka.pdf#page=38) lists further precedents, including doubling and enlargement by powers.

The union $U_p$ of the closed unary local submodules carries a unique compatible rational vector space structure. Restricting to it preserves the order of closed pieces and loses the two ambient scalar readings. This supplies a first step toward $\Omega_u$. Whether independently constructed minimal realizations have isomorphic marked cores remains open. Full reconstruction and a motivic gluing theorem lie beyond this paper. Proposition 16.2 proves an additive result under explicit assumptions.

## Technical abstract

All matrix image ranks on all prescribed reductions can agree for a continuum of different numerical absolute shtukas. They measure what happens inside selected subspaces and can miss the kernel of multiplication on the whole local module.

Fix any presentation satisfying the stated generation, minimality, Frobenius and rigidity hypotheses. Prescribe finitely many nonzero integer multipliers at each prime. We keep its rational and special data and preserve its measured closed local systems up to isomorphism. The new systems agree with one another on both full kernel and image indices for the listed multipliers and all prime multipliers. Each distinct pair has a prime where no finite zigzag of measured full local maps connects them.

For any two presentations satisfying the hypotheses, synchronize marked expressions, including their limits. Agreement of strict dyadic threshold tests on nested pairs in one output coordinate in all three sorts is equivalent to a unique marked isomorphism of the submodule systems in all finite powers. Special vector carriers can still differ in cardinality at every prime. We reconstruct a witness to the numerical definition of ULAM.AI using prior Lean proofs of Alpöge, Anonymous and Claude.

## Reproduce the example

Extract the entire archive. Open `dashboard.html` in a browser for the experiments. [Read further](dashboard.html#further) includes text descriptions of all fourteen companion diagrams. GitHub’s source preview cannot run the controls. Keep the two PDFs beside the HTML file for the reading links. A PDF viewer may ask before opening a second file, so the companion also prints the page numbers.

With Python 3.12, run the following from the extracted directory. The first two commands reproduce the two depth pairs above. The third checks the panel in [All.lean](src/lean/AbsoluteShtuka/All.lean). The last two start from a list, then add 27 before choosing new depths. The last CSV row changes from 27 at depths 2 and 3 to 81 at depths 3 and 4.

```bash
python3 -IB src/python/observations.py --prime 3 --depths 2 4 3 9 27 81
python3 -IB src/python/observations.py --prime 3 --depths 2 3 3 9 27 81
python3 -IB src/python/observations.py --prime 3 12 45 81
python3 -IB src/python/observations.py --prime 3 2 3 18
python3 -IB src/python/observations.py --prime 3 2 3 18 27
```

## Verify the results

Start with the [requirements and resource estimates](tests/README.md). The first command checks the calculations, the offline experiments and the Lean source inventory. The second also compiles the proofs and checks both imports with Lean’s kernel. Choose one.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

To inspect a particular result, find its number in the [proof index](src/lean/results.csv). The row gives the page, the declaration and the exact line of source. In Appendix C, `Input C.4` names the imported result and `§C.4` names the assembly subsection. For Theorem 1.3, open [Thresholds.lean](src/lean/AbsoluteShtuka/Recognition/Thresholds.lean) and compare the observation predicate with the theorem in print. The [Lean guide](src/lean/README.md) explains which hypotheses enter each argument.

### Formal verification report

Each run prints **FORMAL VERIFICATION REPORT** and writes `formal-verification.txt` beside `stages.tsv`. `PASS` identifies a completed check. `FAIL` gives its diagnostic. `SKIP` explains why the check did not run. Find individual records under `checks/` and inspect the cited logs. A failed check or missing required evidence produces a nonzero exit. An abrupt process kill may leave only partial records.

Only a complete default or `--lean` run can issue **FORMAL VERIFICATION PASSED**. The driver validates nine exits and log digests, the input manifest and the two axiom tables against Lean output. See `lean/core/axioms.tsv` and `lean/reader/axioms.tsv` for declaration details. A successful `--quick` run reports **FORMAL VERIFICATION SKIPPED**. Its source scans cannot certify proof dependencies. Review the match between the formal statements and the paper separately.

## Subject classification

- **Primary Subject** `math.AG` — Algebraic Geometry
- **Secondary Subjects** `math.NT` — Number Theory · `math.RA` — Rings and Algebras
- **[MSC2020](https://msc2020.org/)** Primary `11G99` · Secondary `06C05`, `68V20`

## Citation

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/absolute-shtuka>\
**Website** <https://vasja34.github.io/preprints/math-pure/absolute-shtuka/>

Both PDFs share the title below. When referring to an illustration in the companion, identify it as the reader’s companion and give its page.

```bibtex
@misc{Moldavsky2026AbsoluteShtuka,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Absolute Shtukas over {Spec} {$\mathbb{Z}$}: Which Data Determine the Object?},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 21 December 2026. Codex is credited for AI assistance}
}
```

Vadim Moldavsky is the corresponding author. Codex provided AI assistance with the exposition, formalization, computations and preparation of the paper. Send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the relevant page, theorem, Lean declaration or reproducible input. Original credits are recorded in the [bibliography](absolute-shtuka.pdf#page=38), [notice](src/lean/Foundations/NOTICE), [licence](src/lean/Foundations/LICENSE) and [computational notes](src/rust/controls/README.md).
