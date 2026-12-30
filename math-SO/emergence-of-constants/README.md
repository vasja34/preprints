# [Splitting and Observation:<br>The Emergence of 0, +1, −1, i, φ, √2, π and e under Compatible Observations](emergence-of-constants.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Does the same choice of eleven tickets give the same number of pairs?

Take two tickets in order. Put the first back before taking the second. Together they must cost at most four credits. Each tray has eleven tickets you could afford on their own. Look at the two rows and guess which tray wins. A repeated price still belongs to a different ticket.

![After the first ticket costs one, nine tickets remain affordable in the upper tray and five in the lower tray](visualizations/tickets.svg)

**What can one shopper see?** [See the result in pictures](dashboard.html#first-reading) or [open the companion with a one-page guide](visualizations/companion-with-guide.pdf). The new opening leaf is numbered i. Printed page numbers in the [original companion](emergence-of-constants-companion.pdf) stay the same.

## What we found

One tray gives 53 pairs and the other gives 33. The prices even tell us something about the tickets left off the tray. If a multiplication rule of the specified kind produced the prices, the first unexpected price reveals the shape of the rows. We can recover the entire comparison square. As the number of draws grows, agreement about this square can coexist with arbitrarily large disagreement about the shared budget.

[Research PDF](emergence-of-constants.pdf) · [Illustrated companion](emergence-of-constants-companion.pdf) · [Offline Reader Lab](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## The Birth of Constants

[Open the seven experiments](dashboard.html#birth) or follow [the map from splitting to arithmetic](emergence-of-constants-companion.pdf#page=1). Trade a pair of chips for a neutral piece. Make four turns. Open a tree and work backwards from a million leaves. Then use [one board](emergence-of-constants-companion.pdf#page=6) to measure both a diagonal and an area.

Predict how many ordered lists fit a single purse. [Change one sign](emergence-of-constants-companion.pdf#page=8) and watch the two shops change places. For the imaginary quadratic boards, [compare the three tests](emergence-of-constants-companion.pdf#page=9). As the number $k$ of shoppers grows, the condition $A^2/(kR^2)\to\infty$ detects all three limits using just the group size, radius and number of affordable tickets.

## Try it on paper

Write the number of tickets at each price from zero through four. For each first price multiply its frequency by the number of affordable second tickets. Can a row with the same total give a different answer? Try changing just the first price you pay in [the opening experiment](dashboard.html#question).

| Frequencies | Contributions by first price | Ordered pairs | Two separate purses |
|---|---|---:|---:|
| 1, 2, 2, 4, 2 | 11 + 18 + 10 + 12 + 2 | 53 | 121 |
| 1, 2, 0, 2, 6 | 11 + 10 + 0 + 6 + 6 | 33 | 121 |

Now cross out the free ticket and the two tickets at each positive square. In the first tray the first extras cost two. They sit one row above and below the middle. At the end of that row add the price of two horizontal steps squared. The corner costs six, outside the original allowance. Try the same calculation for the second tray before turning to the [drawings](emergence-of-constants-companion.pdf#page=4).

## Construction algorithm

The observer gets the radius, list length and price frequencies through the squared radius. A promise about multiplication lets one infer row spacing and horizontal offsets. With no extra price yet visible, only the central row contributes. Rebuild every bin to check consistency. Then count the remaining choices after each first payment. The [derivation](emergence-of-constants.pdf#page=4), [algorithm](emergence-of-constants.pdf#page=5) and [examples](emergence-of-constants.pdf#page=10) separate these steps.

In the [reconstruction experiment](dashboard.html#recover), change to offset rows, then break a bin and reset. A rejected input fails a consistency check. Passing the check leaves the physical origin of the data open.

```bash
python3 -IB src/python/reference.py 2 2 1,2,2,4,2
```

The first line is `R=2 k=2 A=11 W=15 D=2 B=53 Delta=8`. The next line encloses a finite reading. The command cannot tell how a later budget will grow.

## Why it matters

When many choices share a purse, the scale for one place is the radius divided by the square root of the number of places. A lattice may look dense at the larger scale and coarse at the smaller one. [Theorem 10.1](emergence-of-constants.pdf#page=9) exhibits action families that agree on every separate input yet require different budgets. This gives an observer a reason to record which operation answered two questions.

## What the shtuka contributes

The splitting rules determine the classes and restrict which replacements can act on them. Fixing a unit and counting image classes makes the price intrinsic to a chosen arithmetic. Comparing a map with its shift by the identity provides both integer window tests. Without the arithmetic promise, a finite histogram alone places no restrictions on extra tickets outside it. The counting proof also applies directly to any order meeting the hypotheses.

## What was known and what changes here

| Input | Use here |
|---|---|
| [Foundations](https://github.com/vasja34/preprints/blob/f4310c0cb1872680ba84ea4225e91f8d15f81dc8/math-SO/splitting-and-observation/splitting-and-observation.pdf), Sections 5, 8–9 and [Rules](https://github.com/vasja34/preprints/blob/b1d942e4a794c6b9733503f482c36efc0d9cf012/math-SO/rules-of-observation/rules-of-observation.pdf), Section 2.3 and Appendix B | Equivalence, marked signs, counts and scalar comparisons are inputs. [Section 3](emergence-of-constants.pdf#page=3) separates choices of sign, turn and child names. |
| [Arithmetic Laws](https://github.com/vasja34/preprints/blob/6696d6142fcb583e131aaeadb138c7c0c12a9ae6/math-SO/arithmetic-laws/arithmetic-laws.pdf), Table 1, Sections 8.3, 10, 13 and Appendix D.1 | Use strict realizations, the index and first excess. [Section 7](emergence-of-constants.pdf#page=6) treats a finite cutoff, including a hidden excess. Sections 8–10 allow a new order at each stage. |
| [Mazo and Odlyzko](https://www-users.cse.umn.edu/~odlyzko/doc/arch/high.dim.spheres.pdf), Section 2, and [Dai, Gujjar and Stephens-Davidowitz](https://arxiv.org/abs/2611.40262v1), integer balls | Classical high-dimensional counting and theta bounds. Here the two-dimensional factor can vary and the observer has only prices. Historical priority remains unresolved. |

## Technical abstract

Which constants can two arithmetics share? Let $p$ be the fraction of ordered lists of $k$ individually affordable choices that fit one shared budget. The diagonal and area readings can tend to $\sqrt{2}$ and $\pi$ in both arithmetics while $k p^{1/k}$ tends to $e$ in one and diverges in the other. This fourth paper in Splitting and Observation tracks the choices behind these results. We start with the neutral class, a unit and its opposite, distinguish a square root of minus one from a preferred orientation, and obtain the golden ratio from a rule forbidding equal child names. For an imaginary quadratic order we then recover all three readings from a finite table of costs. Even the corners outside the budget are determined. For varying orders of discriminant $-\Delta$ and positive integer radii $R$, the two geometric limits hold together exactly when $\Delta/R^2$ tends to zero. For $k$ labelled places sharing one budget, as $k$ grows, the exact condition for all three is $k\Delta/R^2\to0$. A test using just the growth of the total count detects this regime without knowing the target constants.

**The main result is [Theorem 9.1](emergence-of-constants.pdf#page=7) on page 7.** [Tile the plane](emergence-of-constants.pdf#page=6), compare product cells with a ball and use [positive Gaussian sums](emergence-of-constants.pdf#page=8) to exclude persistent spacing. Without labelled places the [answer changes](emergence-of-constants.pdf#page=12).

## Proof and computation

| Printed passage | Statement and boundary | Check |
|---|---|---|
| Proposition 3.1 | `threshold` and `ratio_limit` on histories with two distinct child indices | [Names](src/lean/Observables/Names.lean) and [changing the rule](dashboard.html#names) |
| Theorem 7.1 | `recover_window` assumes the excess property. `histogram_words` counts labelled lists | [Formal guide](src/lean/README.md) and [direct enumeration](src/rust/README.md) |
| Theorems 8.1 and 9.1 | `area_limit` and `resolved_squeeze` take the geometric and analytic estimates as inputs | [Proof scope](emergence-of-constants.pdf#page=11) and [finite checks](tests/test_readings.py) |
| Theorem 10.1 | `square_test` proves the divisibility criterion for the specified congruences | [Matrix proof](src/lean/Observables/Turns.lean) and residue comparisons modulo 27 |

The full limit arguments are in the research paper. The code and diagrams accompany this preprint. The bundled integer tables are author data. Third-party dependencies retain their own licences and are installed separately.

## Reproduce the results

Open `dashboard.html` directly. See the [tool versions, ranges and evidence guide](tests/README.md). Use the second command for a clean proof run.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

Each run prints its directory. Read `formal-verification.txt` beside `stages.tsv`. PASS points to the completed check. FAIL includes a diagnosis and log and causes a nonzero exit with partial evidence retained. SKIP records the selected mode or an unmet prerequisite. Quick mode skips formal verification. The full audit permits only `propext`, `Classical.choice` and `Quot.sound` as foundations. A successful kernel replay covers the indexed statements with their actual hypotheses.

## Subject classification

- **Primary Subject** `math.NT` — Number Theory
- **Secondary Subjects** `math.CO` — Combinatorics · `math.RA` — Rings and Algebras
- **[MSC2020](https://msc2020.org/)** Primary `11H06` · Secondary `11E16`, `11K65`, `05A15`, `11B39`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/emergence-of-constants>\
**Website** <https://vasja34.github.io/preprints/math-SO/emergence-of-constants/>\
**DOI** <https://doi.org/10.5281/zenodo.25799421>

Vadim Moldavsky and Codex GPT-6.3 Astra Max, *Splitting and Observation*, fourth paper, 30 December 2026. Correspondence and corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com). AI assistance included drafting, computation and proof checking.

```bibtex
@misc{MoldavskyObservations2026,
  doi = {10.5281/zenodo.25799421},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Splitting and Observation: The Emergence of {0}, {+1}, {-1}, {$i$}, {$\varphi$}, {$\sqrt{2}$}, {$\pi$} and {$e$} under Compatible Observations},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-SO/emergence-of-constants/},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 30 December}
}
```
