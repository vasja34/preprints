# [Gaussian on Every Small Set of Coordinates —<br>A Maximal Gap in Scalar Factorization for the Absolute Shtuka Ω′](gaussian-groups.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can four lights all pass one time in five?

Each light fails half the time. Pick any pair. The two fail together one time in four. How often can they all pass? Multiplying four halves gives 1/16 for four independent lights. We were given only the pair measurements.

![The die has one face for four passes, three faces for two failures and two faces for three failures. After each roll the lights are shuffled.](visualizations/drawing.svg)

Roll a fair die, then shuffle the positions uniformly. On a one let all four pass. On two through four choose two failures, otherwise three. Each light has failure chance 1/2. In six equally weighted rows there are 3 × 1 + 2 × 3 = 9 failed pairs in total. The shuffle spreads an average of 1½ over six pairs, giving each pair exactly 1/4. We got 1/6 for a perfect row. Can we reach 1/5?

Call the number of failures K. Pay one at zero, nothing elsewhere. The bill (K − 2)(K − 3)/6 always pays enough, because no failure count lies strictly between two and three. Its average is fixed. The mean of K is 2, and the mean of K² counts the two single failures plus twice the 1½ failed pairs, giving 5. Our bill therefore averages (5 − 10 + 6)/6 = 1/6. This rules out 1/5. Try [six lights](dashboard.html#bill) before checking the [paper exercise](gaussian-groups-companion.pdf#page=3).

## Two meanings of passing together

The count bound is classical. What makes it useful here is that we measure a shared background as well as the sensors. For any two sensors in a block, the measured triple includes the background. Once we fix that one reading, the two private parts are independent in any ordinary model fitting the data. Counts then bound the chance of avoiding a low block and the chance of getting through one.

The Absolute Shtuka Ω′ assigns each test a subspace. The size left by all tests is the normalized dimension, or rank, of the intersection. In a reference of size 0.90, if each of four cuts costs at most 0.01 of the whole, at least 0.86 remains. A cut removes no more from a smaller subspace. The reference is an extra tool for the bound. Only the sensors and backgrounds are measured.

**One test, opposite predictions.** In the paper’s explicit array of 2<sup>256</sup> blocks, every measured triple has the same law as in a single Gaussian model, for all levels. At the common level −24 the full intersection has rank above 0.992. Every joint probability model fitting those local measurements puts the chance of passing below 0.004. Move the auxiliary reference from −19 to −18.95 to get a better estimate with no change in what is measured. Rebuild for groups of four and the old estimate at −19 becomes useless. A change to −18.75 restores a gap. Try [both changes](dashboard.html#reference).

## What the result says

In a sequence of systems with m readings the measured groups may grow to any size h ≥ 3 with h/log m tending to zero. A single centered Gaussian vector fits all these groups. Even the worst discrepancy under regrouping weighted averages, multiplied by √(log m), tends to zero. Yet at moving levels the rank tends to one and the supremum over all compatible ordinary laws tends to zero. A compatible law may have arbitrary dependence beyond the measurements.

**What changes when we open each block?** The set of failing blocks can have almost the same law under every compatible ordinary model. Yet recording exactly which sensors fail can separate two such models. In one family the largest possible probability difference for that detailed record follows the upper tail of the Gumbel distribution as the test level moves. The two models can keep exactly the same readings in every block if the readings are sorted without names. [Try one swap on eight sensors](dashboard.html#resolution) and see the [limiting curve](gaussian-groups.pdf#page=16). The marked rank concerns the intersection for complete passage.

A different comparison uses a Gaussian family on the same carrier, matching the pair correlations and having Gaussian pairs between corresponding readings. If each distance is at most r, the worst error against that family has order min(1, r log m). Having small grouping discrepancies does not itself provide those distances. These statements assume the numerical marking laws in the article. Ordinary data collected with a joint distribution already have a joint law. The result supplies no test of fraud.

| Reader’s question | Start here |
|---|---|
| Why do we measure the background? | [Illustrated block](gaussian-groups-companion.pdf#page=3) · [probability reduction](gaussian-groups.pdf#page=8) |
| Which readings are observed? | [Measurement rules](gaussian-groups.pdf#page=3) · [construction](gaussian-groups.pdf#page=5) |
| What does the reference cost? | [Three losses](gaussian-groups.pdf#page=12) · [two count estimates](gaussian-groups.pdf#page=12) |
| Can changing the order of averaging help? | [A counter merge](dashboard.html#mergeStep) · [all trees](gaussian-groups.pdf#page=6) |
| Which probabilities can occur? | [Two finite laws](dashboard.html#window) · [the limiting range](gaussian-groups.pdf#page=9) |
| Can the names matter more than the count? | [Optimal event](gaussian-groups.pdf#page=14) · [two resolutions](gaussian-groups.pdf#page=16) · [the eight labels](gaussian-groups-companion.pdf#page=5) |
| Which limits are possible in several groups? | [Moment condition](gaussian-groups.pdf#page=18) · [same totals and marginals](gaussian-groups.pdf#page=19) |
| When does a nearby Gaussian family suffice? | [Precise comparison](gaussian-groups.pdf#page=4) |

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](gaussian-groups.pdf#page=3), [construction](gaussian-groups.pdf#page=5), [limitations](gaussian-groups.pdf#page=13) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports 494 repeated-label inputs, 508 pairs of roots, 606 exact records and 16 interval certificates. Try these commands.

```bash
python3 src/python/reference.py lights 4 1/2
python3 src/python/reference.py counts 8 3 1/8
python3 src/python/reference.py cube
python3 src/python/reference.py tree 3 4
python3 src/python/reference.py certify 256 3 0.4 24 19 18.2
python3 src/python/reference.py certify 256 4 0.4 24 19 18.2
python3 src/python/reference.py certify 256 4 0.4 24 18.75 18.2
```

Expect 1/6 for four passes, 21/64 and 203/512 for no low blocks, a maximum gap of 11/32 for arbitrary events, 7/10 for the 256 cube patterns and 1/8 for both squared tree bounds. The three reference decisions are `SEPARATED`, `INCONCLUSIVE` and `SEPARATED`. For the count laws, 8 3 1/6 gives the boundary gap 22/27. The call with 8 3 1/5 is rejected because the short law would have a negative mass. The cube uses signs relative to the measured background. For the large common-threshold certificate, arguments are log base two of the number of blocks, local order h, weight a, test magnitude u, reference magnitude w and danger cutoff magnitude d₀. The calculator checks the stated positivity conditions before dividing.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `math.PR` — Probability
- **Secondary Subjects** `math.ST` — Statistics Theory · `math.MG` — Metric Geometry
- **[MSC2020](https://msc2020.org/)** Primary `60E15` · Secondary `60G15`, `60G70`, `51F99`, `06C05`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/gaussian-groups>\
**Website** <https://vasja34.github.io/preprints/math-pure/gaussian-groups/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *Gaussian on Every Small Set of Coordinates — A Maximal Gap in Scalar Factorization for the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026gaussiangroups,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Gaussian on Every Small Set of Coordinates --- A Maximal Gap in Scalar Factorization for the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
