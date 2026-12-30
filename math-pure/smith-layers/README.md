# [Smith Forms of Weighted Boolean Cuts<br>and Sharp Local Lengths in Absolute Shtukas](smith-layers.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you tell two clocks apart through a one-digit window?

One clock has three positions, the other nine. Start both at zero. Their hands advance one step at each tick. Write the numbers in base three, where 10 means one group of three. You see only the last digit. Predict what happens at tick three.

Both windows show 0. Even after nine ticks, both have shown the same repeating digits 0, 1, 2. They have returned to their starting positions. Waiting longer cannot help. Open a second window at tick three.

![At tick three the short clock in the rounded window shows 00 and the long clock in the square window shows 10.](visualizations/clocks.svg)

The hidden digit records a complete group of three. It takes a **new question** to see that group. [Move the clocks](dashboard.html#question) or [read Two Clocks, One First Reading](smith-layers-companion.pdf).

## What we found

A direction that disappears from a table of remainders can reappear after one division, two divisions, or many more. We give an exact rule for a family of weighted tables. At weight five, integer operations turn a table with 770 rows into 594 easy positions and a table of just three rows. The three remaining multipliers are 5, 5 and 10. Their product is 250.

## Try it on paper

Write the lists of multiples of 3 and 9. Keep the multiples of three in each and divide those by three. The first new list contains 1. The second needs another step to get there. For a different challenge start with multiples of 3 above and multiples of 9 below. Initially both have last digit zero. After one step only the upper list contains 1. [Try the false stopping rule](dashboard.html#layers).

## Construction algorithm

[Derivation](smith-layers.pdf#page=4) · [Construction Algorithm](smith-layers.pdf#page=5) · [Correctness](smith-layers.pdf#page=6) · [Eliminate one column](dashboard.html#pivot)

For two represented images X and Y form their sum and keep Y beside it. Read both residue ranks, add their difference and construct two new presentations. Each new input keeps all outputs divisible by the prime and divides them. At depth N the answer uses 2N whole-image ranks. A zero gain need not be final. The full directed index is the supremum under continuity. It may be infinite.

## Why it matters

Testing five alone misses the factor two in 250. Adding a column counting omitted pairs produces an entirely different error. The multiplier 90 loses one direction modulo three, yet contains two factors of three. With a further change to that column, all initial field ranks can stay unchanged while the length at three grows without bound. [See the exact certificate](smith-layers.pdf#page=17).

## What an absolute shtuka measures

An absolute shtuka lets us compare two orders of calculation. Make the table act and then specialize at a prime, or specialize the inputs first and then apply the table. The second image can be smaller. When each input is a copy of the same marked space of mass one, the [local length of this gap](smith-layers.pdf#page=7) is three at five and one at two for the original table. Measured per output of the full tensor addition map these are 3/2048 and 1/2048.

Now keep the addition matrix fixed. Use horizontal pairs (x, 0) on the first two groups of columns and tilted pairs (x, 10ᵏx) on the last group. For every positive k the input reductions at two and five stay the same. The full local lengths are **42k + 3 and 42k + 1** at five and two, respectively. [Change k in the Lab](dashboard.html#graph) and try to explain the 42. The [weight-five application](smith-layers.pdf#page=11) explains the 42. The [two-input formula](smith-layers.pdf#page=9) uses one directed profile and the Smith factors of a projected matrix. For example, at depth two the most that two admissible inputs of mass one can hide at five is 87. There are 42 positions with 25 choices each, and three more with five choices each, in the projected table modulo 25. Their product is 5⁸⁷. The exponent is the answer. Both k = 2 and k = 3 attain it, although their full lengths are different.

The [sharp maximum](smith-layers.pdf#page=10) applies to two distinguished subspaces of the same positive mass, with zero rational intersection and the same prescribed horizontal reduction. The maximum at depth N is the mass times the base-p logarithm of the number of kernel vectors of the projected matrix modulo pᴺ. A single choice of graphs attains every maximum through a chosen finite cutoff. With the named step of mass one half, all the lengths above halve. These are external copies with explicit integer maps. Identifying them with an internal tensor stage would require matching its marks and normalization.

## What was known and what changes here

[Rodgers](https://www.everythingequation.com/publications/research-editions/common-arithmetic-integers.pdf#page=3349) and the earlier unary measurement work already treat prepared inputs and truncations. [Brox](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/9d431aaca7ee095982adfcd97c5b71b042790187/research/intrinsic-comparison/replicated-boolean-torsion.md) gives the odd prime-weight family and the first elimination. His [equal-weight calculation](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/9c623e08b2d2cd95a2e8112b08debff07f641f47/research/intrinsic-comparison/flat-triples.md) is a direct precedent for saturation. The [weighted chain comparison](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/9c623e08b2d2cd95a2e8112b08debff07f641f47/research/foundations-rebuild/ordinary-tensor-meets-across-a-swapped-paid-axis.md) treats a different tensor problem with an integral error bound. The [subset basis](https://arxiv.org/pdf/2310.09227v2#page=3) is classical. Here the remaining integral elimination accepts arbitrary extra level statistics and gives the exact Smith list for every original weight. [Compare the hypotheses](smith-layers.pdf#page=3).

## Technical abstract

For 2r light positions, a heavy position of weight r and common cutoff r, the middle inclusion matrix reduces over the integers to three rows after a specified number of unit factors. For r ≥ 4 its residual factors are g, g, gε, where g is the gcd of the interior binomial coefficients in row r and ε is two exactly when r − 1 is a power of two. The small indices are 2 and 9. Each added statistic supported on light-only levels requires at most one more row. For the full cokernel, subtract its free rank per layer before reading torsion length. The [pin experiment](smith-layers.pdf#page=18) recovers multiplicities by second differences.

## Proof and computation

The [proof index](src/lean/results.csv) maps 1,808 declarations, including 1,238 theorems and lemmas, to the paper. The [Lean guide](src/lean/README.md) gives the shortest reading path from the arithmetic laws through Theorem 7.3 to the fixed weight-five matrix on a constructed object. Other routes cover the original integral matrix, the actual tensor cuts, the observer algorithm and the supplemental proofs.

The [formal scope](smith-layers.pdf#page=24) distinguishes mathematical statements from program tests. For independent checks see the [Rust controls](src/rust/README.md), [integer reference](src/python/reference.py) and [experiment sources](visualizations/README.md). The proof project includes the required sources from the earlier construction, including [prior formal work](https://math.mit.edu/~drew/alpoge-anon-claude/). Its [register](src/lean/Foundations/upstream.tsv), [notice](src/lean/Foundations/NOTICE) and [licence](src/lean/Foundations/LICENSE) travel with the sources.

## Reproduce the results

Open [dashboard.html](dashboard.html) in an ordinary browser. For verification extract the complete folder, enter it and follow the [prerequisites](tests/README.md). Run the [driver](src/verify_results.sh) from this directory.

```bash
bash src/verify_results.sh
```

The driver prints a fresh run directory and saves stages.tsv and formal-verification.txt there, including on failure. The default mode builds the proof library and independently replays both import closures. Add --offline for installed tools and cached dependencies. Use --quick for controls without Lean compilation or --lean for formal checks alone. A quick success reports formal verification as skipped.

## Subject classification

- **Primary Subject** `math.CO` — Combinatorics
- **Secondary Subjects** `math.RA` — Rings and Algebras · `math.AC` — Commutative Algebra
- **[MSC2020](https://msc2020.org/)** Primary `05B20` · Secondary `15B36`, `15A21`, `13C13`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/smith-layers>\
**Website** <https://vasja34.github.io/preprints/math-pure/smith-layers/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Smith Forms of Weighted Boolean Cuts and Sharp Local Lengths in Absolute Shtukas*. Research preprint, 26 December 2026. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem, page or input that reproduces the issue.

```bibtex
@misc{MoldavskySmithLayers,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Smith Forms of Weighted Boolean Cuts and Sharp Local Lengths in Absolute Shtukas},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  year = {2026},
  note = {Research preprint. Codex provided AI assistance.}
}
```
