# [Splitting and Observation:<br>One Finite Sentence Can Rule Out Infinitely Many Arithmetics](shared-laws.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Would you bet on seven?

A friend has a rule. She says yes to 1, 3 and 5, no to 2 and 4. Is she picking out the odd numbers? Before you guess what she will say at 7, try a second rule. Cut a strip of fifteen squares into equal pieces. Say yes only if the last piece ends exactly at the edge.

![Three pieces of five end exactly at the edge. Two pieces of seven leave one crossed square.](visualizations/strip.svg)

Three fives fit. Two sevens reach 14. Your two rules give different answers at 7, but a longer strip could have fooled you again. A strip of 105 fits 3, 5 and 7. Every finite stretch of this game can be imitated with the right strip.

Now hide the number inside a machine. You may join arrows, reverse them and multiply using the machine. You can ask whether two results agree. You cannot ask for the hidden setting directly. Can a **single fixed question** still pick out every odd setting?

## What we found

Two unknown strips suffice. One can never do this, even if you reuse it in many equations. For one unknown the answer eventually settles down. The second lets a working mark move with the setting. More generally, for any chosen length one finite question accepts exactly the settings that are not multiples of that length. It can rule out infinitely many multiplications that gave exactly the same observation records. The question adds information beyond those records.

[Research PDF](shared-laws.pdf) · [Illustrated companion](shared-laws-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Try it on paper

A machine at forward setting 3 takes a five-arrow strip, replaces each arrow with five arrows, then stretches each by three. The machine square has 3 × 5 × 5 = 75 arrows. Fifteen joined copies of the original also have 75. Cancelling the trial length leaves 3 × 5 = 15. If we change the setting to 5 we must change the trial to 3. No positive trial works at 7. A neutral trial would always work, so the question explicitly excludes it.

To understand the second unknown, take five cards marked 2, 3, 6, 5 and 10. Subtract each card from the same square, multiply the five answers and divide by 8. The result is our moving mark. Before checking the last line, predict whether it will be divisible by 7.

| Copies t | Five differences | Mark x | What the setting can use |
|---|---|---|---|
| 0 | −2, −3, −6, −5, −10 | −225 | 75 backward blocks of 3 |
| 2 | 2, 1, −2, −1, −6 | −3 | One backward block of 3 |
| 4 | 14, 13, 10, 11, 6 | 15015 | 2145 forward blocks of 7 |

Both x and t times x must split into whole blocks of the hidden length. At 7 the final pair gives the trials 2145 and 8580. At 2 no choice can work. The product always has exactly three factors of two, all spent on the division by 8. The [Reader Lab](dashboard.html#lines) shows how these three factors move between cards. The rows are selected trials. A faster choice for 7 is t = 3, giving the mark −63.

## Construction algorithm

The observer is given a positive target h. No hidden length or special strip enters the formula. In the [derivation](shared-laws.pdf#page=4) we first ask which way successful trials can move. Then we make an equation with two inputs, preventing a fraction from slipping through as their ratio. The [Construction Algorithm](shared-laws.pdf#page=4) supplies five cards per maximal prime power of h. All alternatives reuse the same two slots. A separate witness search can use the actual setting later. The [worked examples](shared-laws.pdf#page=10) include both a failed trial and a failed world.

## Why it matters

The same observations can leave incompatible laws possible. On four free rows, a nonneutral square can equal twice its input in one world and three times its input in another. No compatible world supports both. The [transfer theorem](shared-laws.pdf#page=7) tells us exactly when all common or possible laws of a given kind survive a change of candidates. A finite sample can conceal the need for two unknowns, no matter how large it is.

## What the shtuka contributes

The trades give a neutral piece, reversal and cancellable substitution. Stretch each witness by the same nonneutral instruction. Every term then evaluates in a common reference arithmetic, with all entries confined to one image. Injectivity reflects inequalities as well as equations. A neutral coefficient would collapse the whole image. Naming a forward arrow also invalidates the transport. In [ordinary coordinates](shared-laws.pdf#page=12) the worlds are the ideals dℤ with no named multiplicative unit.

## What was known and what changes here

| Prior statement | What it gives | Use in this paper |
|---|---|---|
| [Foundations](https://doi.org/10.5281/zenodo.25772448), Theorems 5.1 and 5.3, Lemma 5.4 | Substitution, distributive products and cancellation | [Embedding order](shared-laws.pdf#page=4) and transport of arbitrary Boolean matrices |
| [The Rules of Splitting, Observation and Counting](https://doi.org/10.5281/zenodo.25793604), Theorems 3.9 and 3.11 | Common identities and a square test for divisors of one length | [Uniform exclusion](shared-laws.pdf#page=5) handles all nonmultiples in one existential question |
| [Parity on Row Triples Reveals Which Multiplications Fit](https://doi.org/10.5281/zenodo.25808241), Theorems 7.1, 7.2 and 8.1 | The exact tail of compatible lengths | [Forced laws](shared-laws.pdf#page=7) and [joint answers](shared-laws.pdf#page=8) |
| [Hyde and Spearman](https://doi.org/10.12988/imf.2013.35112), equation (1), and [Mishra](https://arxiv.org/pdf/2102.08379v1), Theorem 1 | Products of quadratics with local roots | [A cap at one prime](shared-laws.pdf#page=6) and conversion to a guarded assembly equation |

The familiar preservation argument gives sufficient conditions for inclusion. The new construction supplies converse witnesses for these classes. Historical priority for this precise combination remains unresolved. The paper does not determine what quantifier alternation can express.

## Technical abstract

Four observation rows can leave infinitely many multiplications indistinguishable. Which arithmetic laws survive every choice? Each multiplication is determined by an assembly whose reduced length is a positive integer. For every fixed positive length \(h\) we construct a finite existential sentence true exactly when the coefficient length is not a multiple of \(h\). The sentence uses two variables and names only the neutral object for joining. For each prime power, five quadratic differences yield a guarded equation whose solutions have integral slope. This construction gives exact divisibility criteria for transferring common and possible laws between arbitrary nonempty classes, for a single existential or universal block over Boolean combinations of equations. Two variables can be necessary to witness failure, although one suffices to imitate every finite sample of existential answers. We determine the exact unary cost in product occurrences. Finite anonymous panels with distinct settings all force the same existential laws, while their universal laws recover the shortest compatible length.

**[Theorem 7.1](shared-laws.pdf#page=5) supplies the separator for [Theorem 9.1](shared-laws.pdf#page=7).** Transport all entries to the same image. Force the second entry to be an integral multiple of the first. Count factors at one prime while [supplying all other prime powers](shared-laws.pdf#page=6). A failure of transfer provides the target length. For arbitrary infinite classes this last input need not be effectively discoverable.

## Proof and computation

| Claim | Lean entry | Scope and independent check |
|---|---|---|
| [Embedding](shared-laws.pdf#page=4) | [embedding_iff and reference_spectrum](src/lean/Splitting/Laws.lean) | Representatives modulo the trades. Test both signs by stretching all entries together. |
| [One sentence](shared-laws.pdf#page=5) | [constructed_barrier](src/lean/Splitting/Closure.lean) with [barrier_syntax](src/lean/Splitting/Syntax.lean) | Matrix fixed before the coefficient. [Direct evaluation](src/python/laws.py) checks 1061 successes in both directions and 91 obstructions. |
| [All four transfers](shared-laws.pdf#page=7) | [class_orders](src/lean/Splitting/Closure.lean) | Arbitrary live classes. [Independent tests](tests/test_arithmetic.py) enumerate closed truth sets on lengths 1 to 6. |
| [Anonymous profiles](shared-laws.pdf#page=8) | [anonymous_profiles_iff](src/lean/Splitting/Profiles.lean) | The threshold equivalence is an input. The [table](src/python/tables/profiles.csv) compares two cutoffs. |
| [Price](shared-laws.pdf#page=9) and [arity](shared-laws.pdf#page=10) | [relative_price and optimal_price](src/lean/Splitting/Arity.lean) · [strict_classes and finite_imitation](src/lean/Splitting/Gap.lean) | Given incomparable maxima, unshared terms. The exact partial-sample grouping criterion and Horner variant have written proofs. [The tests](tests/test_arithmetic.py) include 729 partial tables. |

The [formal scope](shared-laws.pdf#page=11) distinguishes indexed proofs from written refinements. The seven [finite controls](shared-laws.pdf#page=11) compare 10924 rows exactly. The Rust and Python programs are separate from the general proofs.

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. No server or internet connection is needed to experiment. From the article folder run

```bash
python3 -IB src/python/reference.py --witness 2 7
python3 -IB src/python/reference.py --witness 2 2
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first pair returns X = 2145, Y = 8580 and then a blocked verdict. These examples alone skip both the native tables and the proofs. Quick mode checks calculations, pages, tests and source integrity and reports formal verification as skipped. The full mode builds Lean 4.37.1 and replays both import roots, allowing only `propext`, `Classical.choice` and `Quot.sound`. See the [requirements and instructions](tests/README.md) for the Python lock, Chromium, Rust and offline procedure. The console report is saved as `formal-verification.txt` beside `stages.tsv` in the printed run directory. Follow each status to its log and the [proof index](src/lean/results.csv).

## Subject classification

- **Primary Subject** `math.LO` — Logic
- **Secondary Subjects** `math.RA` — Rings and Algebras · `math.NT` — Number Theory
- **[MSC2020](https://msc2020.org/)** Primary `03C60` · Secondary `03C07`, `11A07`, `11C08`, `13L05`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/shared-laws>\
**Website** <https://vasja34.github.io/preprints/math-SO/shared-laws/>\
**DOI** <https://doi.org/10.5281/zenodo.25809979>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Splitting and Observation: One Finite Sentence Can Rule Out Infinitely Many Arithmetics*. Research preprint, 2026. Codex provided AI assistance. Corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com), [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785).

```bibtex
@misc{MoldavskySharedLaws2026,
  doi = {10.5281/zenodo.25809979},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  title = {{Splitting and Observation: One Finite Sentence Can Rule Out Infinitely Many Arithmetics}},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-SO/shared-laws/},
  note = {Research preprint}
}
```
