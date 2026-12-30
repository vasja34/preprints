# [Entropy and Hidden Smith Length on a Complementary Pair —<br>A Diagonal Test for the Product Inequality of Absolute Shtukas](smith-entropy.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Is the hidden number four?

A friend chooses a whole number from 1 to 16. You have to find it. Each turn you may ask whether a power of a prime divides the number. Two and four both got a yes. If eight gets a no, would you stop?

Write down the four multiples of four that fit. Cover the last column of the drawing. Cross out the rows with a yes at 8. Which question could settle what is left?

![Divisors of 4, 8, 12 and 16. Each row records yes or no for division by 2, 4, 8, 16 and 3 in that order.](visualizations/divisors.svg)

Both 4 and 12 survive. Even the entire list of powers of two gives the same answers on these two numbers. Asking about three separates them. Change the third question to 16. A yes there alone forces 16.

There is a useful shortcut hidden in the first two replies. Write the number as 4 times something. That factor is at most four. All primes above four have disappeared from the problem without being asked about. The order in which you spend questions matters. The bound of 16 comes from the diagonal in the product inequality for absolute shtukas. To see the operation it measures, start with a grid.

[Try your own replies](dashboard.html#question) · [Read the illustrated companion](smith-entropy-companion.pdf) · [Go to the research article](smith-entropy.pdf)

## Why does the game start at sixteen?

Draw a horizontal step of one square and another step one square right and D squares up. Allow the reverse moves too. The height changes by multiples of D. So the grid splits into D classes. A pair of such directions is a simple lattice model.

On two rows, allow the first direction in one and the second in the other. Now add the same grid point to both rows. In the difference this common move cancels. The same D remainders are left. The product inequality for absolute shtukas gives this diagonal test a cost limit. In the plane the cost is log(D)/2 and the allowance is twice log 2. Hence D ≤ 16. Try a rise of 17 in [the diagonal experiment](dashboard.html#rise).

The difficult implication goes from one diagonal to every ordered list allowed by the model. Keep a separate list of independent columns for each direction. A column kept by both can carry an extra factor D. Empty rows cancel some of those factors. The proof counts exactly how many survive and builds one table of weights to pay for all the prime contributions.

## How can a product of four lose information?

Imagine one dial with four positions, or two dials with two positions each. In each dial, addition wraps around. Both systems have four states. Doubling sends two states of the first system to zero and all four of the second. The [two-column experiment](dashboard.html#split) turns those counts into actual intermediate indices. Its final products are 2 × 2 and 4 × 1. Change the multiplier to four. The intermediate readings now agree as well.

A prime-power question in the larger game returns the number of dial sizes divisible by that power. Such counts are called **layer widths**. Add the widths for one prime to get its **length**. The puzzle above uses a single dial. Several dials are reconstructed in divisibility order, up to isomorphism of the group. Their coordinates in the original lattice are beyond the measurements.

For a researcher comparing local lengths, two decisions follow. Keep the intermediate indices if the group matters. When ranks grow, also check the depth and the primes being discarded. A single cyclic group of order 2^(2N) at equal dimensions has normalized binary length 2. Every fixed number of normalized layers tends to zero. [Build both losses](dashboard.html#length) in one group and check [the rank-eight calculation](smith-entropy.pdf#page=15).

## Where the absolute shtuka enters

The arithmetic product law compares integral errors at all primes with the price of one transport. Opposite paths of a binary coordinate in a constructed absolute shtuka supply two actual cuts of rank one half at zero. Symmetry and absence of an atom give the ranks. The product law supplies the bound on their diagonal cost. This is [Theorem 8.2](smith-entropy.pdf#page=9). An independent comparison with that cost is needed to transfer the conclusion to given lattice data.

The converse is proved for one complementary pair in a fixed ordinary lattice. The allowed input spaces are zero, the two summands and the whole space. Adding a third nontrivial direction can mix the two coordinates in one row. The method of separate flags then loses its justification. Whether arbitrary limiting profiles occur on arithmetic objects remains open here.

## Earlier work and the additional assertions

| Closest comparison | What is used or already known | Additional assertion and scope |
|---|---|---|
| [ULAM.AI, Definition 5.2(A5) and pp. 13–14](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf) and [one pair of lines](https://github.com/eliottcassidy2000/math/blob/f8a115678b6ae5bc4c4058bb4b8889a753d7092f/research/absolute-shtuka-four-line-entropy-minimax-polarization.md) | The arithmetic law, its diagonal allowance and the necessary planar bound 16 | [Theorem 7.7](smith-entropy.pdf#page=8) gives the converse and sharp signed slack in every positive pair of dimensions for the four inputs. |
| [Absolute Shtukas over Spec ℤ, Theorem 1.1, §5.2 and Lemma A.2](https://github.com/vasja34/preprints/blob/dd2d3d87cd04c056c924a025050191f1856f12f0/math-pure/absolute-shtuka/absolute-shtuka.pdf) | An existing numerical realization and the treatment of initial columns | [Proposition 8.1](smith-entropy.pdf#page=9) retains the assigned integral endpoint. The next theorem selects opposite cuts in this realization. |
| [Smith Forms of Weighted Boolean Cuts, Theorem 7.3](https://github.com/vasja34/preprints/blob/dd2d3d87cd04c056c924a025050191f1856f12f0/math-pure/smith-layers/smith-layers.pdf) and [common-frame comparison, AP-007](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/9c623e08b2d2cd95a2e8112b08debff07f641f47/research/foundations-rebuild/smith-tails-for-a-cut-in-one-common-frame.md) | Local kernel counts in marked split data and bounds in a common frame | [Theorem 8.3](smith-entropy.pdf#page=9) and [Theorem 8.6](smith-entropy.pdf#page=10) measure the quotient inside a two-column test. The [recovery section](smith-entropy.pdf#page=10) counts individual width replies. |
| [Rodgers, Example A13.11, p. 324](https://www.everythingequation.com/publications/research-editions/common-arithmetic-integers.pdf) | Examples of loss at increasing depths and moving primes | [Theorem 10.5](smith-entropy.pdf#page=13) characterizes all three simultaneous limiting records under the four-input bound, with estimates at each rank. |

The background includes [Goursat's lemma](https://arxiv.org/abs/1109.0024v3), [Smith decomposition](https://arxiv.org/abs/1602.00166v2) and [weighted permutation marginals](https://arxiv.org/abs/1811.02933v2). The [literature discussion](smith-entropy.pdf#page=2) specifies the comparisons. These are claims about results and hypotheses. Global priority remains unresolved.

## Technical abstract

One diagonal column decides the product inequality for absolute shtukas in a four-input lattice model. All completed index products determine only the order D of the quotient by the sum of two saturated lattices. First indices of two-column tests recover its Smith factors.

Fix complementary rational subspaces U, W of positive dimensions p, q in rank N = p + q. Allow repetitions of 0, U, W, U + W and every ordered list of integer columns reaching full rank. The largest uniform slack per U or W row is h(p/N) − log(D)/(2N), with binary entropy in nats. As ranks grow in a fixed positive rational ratio, we classify the simultaneous limits of normalized layer widths, prime valuations and log order. Length can escape to greater depths and logarithmic cost to larger primes. Given the dimensions and a pass, the optimal deterministic worst-case number of adaptive layer queries equals the number of primes up to the order bound. Fixed schedules need every prime power up to that bound. On a constructed absolute shtuka we prove the diagonal bound for opposite cuts at zero. The converse concerns the lattice model.

## Construct and check

**Theorem 7.7 on [page 8](smith-entropy.pdf#page=8)** gives the optimum. The proof has three main steps.

1. [Put the lattice in projection coordinates](smith-entropy.pdf#page=3) and form the two rational flags in the given order. Record the integral square matrices X and Y of selected columns.
2. [Compute the exact product](smith-entropy.pdf#page=7) by counting the common choices and subtracting the empty rows. Keep the step indices separately for reconstruction.
3. [Give each permutation weight equal to the product of its absolute entries](smith-entropy.pdf#page=8). Normalize and mix the two marginal tables in the dimension ratio. Entropy covers the remaining joint charge. The diagonal forces equality in the slack bound.

Read the [derivation](smith-entropy.pdf#page=5) and the [Construction Algorithm](smith-entropy.pdf#page=5) together. In [Two flags](dashboard.html#flags) choose **Signed example**. The two volumes are both 3, yet the weight sums are 3 and 5. In the last row check ½ × 2/3 + ½ × 4/5 = 11/15. Omit the last column. The flags are unfinished, so there is no completed test. Reset and reverse the order of the opening two columns. The product changes from 4 to 1.

| Printed assertion | Lean source in the SmithEntropy namespace | Check and boundary |
|---|---|---|
| [Theorem 7.4](smith-entropy.pdf#page=7) | [Gluing.product_identity](src/lean/SmithEntropy/Product.lean) | Both flags complete. Independent primal and dual lattice calculations check each jump. |
| [Theorem 7.7](smith-entropy.pdf#page=8) | [Gluing.maximum](src/lean/SmithEntropy/Sharp.lean) | One transport per full test. The diagonal pins down the signed slack. |
| [Theorem 8.2](smith-entropy.pdf#page=9) | [ArithmeticTest.on_bit](src/lean/SmithEntropy/Witness.lean) | One previous arithmetic witness. The bound concerns its cuts. |
| [Theorem 8.6](smith-entropy.pdf#page=10) | [Probe.first_iff and Probe.totals_iff](src/lean/SmithEntropy/Distinguish.lean) | Compare the same dimensions. No pass promise for the two equivalences. |
| [Proposition 9.2](smith-entropy.pdf#page=11) | [Layers.accept_iff and Layers.unique_iff](src/lean/SmithEntropy/Transcript.lean) | Partial answers can be inconsistent. Compare all possible groups at small bounds. |
| [Theorems 9.3 and 9.4](smith-entropy.pdf#page=11) | [Layers.fixed and Layers.adaptive](src/lean/SmithEntropy/Classification.lean) | One reply per address. Worst case under a known cap and width bound. |
| [Theorem 10.5](smith-entropy.pdf#page=13) | [Escape.three_limits](src/lean/SmithEntropy/ThreeLimits.lean) | One sequence in fixed positive rational proportions. The finite calculator handles a family with exact floors. |

The [proof map](src/lean/results.csv) includes 508 declarations and their source lines, of which 336 are proofs. See the [Lean guide](src/lean/README.md), [formal foundations](https://math.mit.edu/~drew/alpoge-anon-claude/), [licence](src/lean/Foundations/LICENSE), [notice](src/lean/Foundations/NOTICE) and [source inventory](tests/lean/sources.tsv). Formal proofs concern the stated mathematics. The software checks use separate algorithms.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. No installation is needed to read the static worksheets. The [Lab notes](visualizations/README.md) give the editable ranges and recovery instructions. From the folder containing this file run

```bash
python3 -IB src/python/reference.py
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first command builds the [Rust control](src/rust/README.md) in a temporary directory and compares 1025 exact output rows. Expect 487 chains, 2006 steps, 474 finite profiles, 163512 ordered comparisons and the two signed products 324. This run checks no Lean proofs. The [verification guide](tests/README.md) lists dependencies including Python, Chromium, Cargo, the pinned Lean 4.37.1 toolchain and Mathlib. It also explains offline use and a formal-only command.

The quick run checks sources, calculations, browser behavior and reporting. Its formal status is **SKIPPED**. The full run additionally rebuilds the project and requests separate fresh kernel replays of both roots. The only permitted logical foundations are propositional extensionality, classical choice and quotient soundness.

The driver prints the run directory and the final report. Match each PASS to its completed operation, each FAIL to the diagnostic and cited log, and each SKIP to its mode or missing prerequisite. The saved `formal-verification.txt` sits beside `stages.tsv`. Failures return a nonzero exit and keep the partial report. Check the [evidence paths](tests/README.md) before relying on a verdict.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `math.IT` — Information Theory · `math.RA` — Rings and Algebras
- **[MSC2020](https://msc2020.org/)** Primary `11H06` · Secondary `15A21`, `94A17`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/smith-entropy>\
**Website** <https://vasja34.github.io/preprints/math-pure/smith-entropy/>

```bibtex
@unpublished{MoldavskyCodexSmithEntropy,
  title = {Entropy and Hidden Smith Length on a Complementary Pair --- A Diagonal Test for the Product Inequality of Absolute Shtukas},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  year = {2026},
  note = {Research preprint, 27 December. Codex provided AI assistance.}
}
```

Send corrections with the page, entry or reproducing input to [Vadim Moldavsky](mailto:vajsa34@gmail.com), [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785). Codex provided AI assistance.
