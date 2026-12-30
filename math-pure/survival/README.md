# [How Long Can a Composite Image Stay Hidden? —<br>Factorization in the Absolute Shtuka Ω′](survival.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## When does the first light come on?

Write down the numbers zero through seven. Multiply them all by two. How many different remainders do you get on division by four? You get zero and two. Start over and multiply the same numbers by eight. This time there is just one remainder. If you wait until the divisor is 64, both lists again have eight distinct answers.

![The first list gains answers on layers two to four and the other on four to six](visualizations/drawing.svg)

One light means that the number of answers has doubled. [Choose the depth](dashboard.html#dials) or [work it out on paper](survival-companion.pdf#page=1). Try **First difference**, then **Read the end**. Each list finishes with three lights. They missed each other in four boxes. The [two-dial calculation](survival.pdf#page=7) explains how two histories can have identical stage sizes, new losses and eventual totals.

## When should I wait for a stronger signal?

Choose **First difference**, then **Best depth** in the [dial experiment](dashboard.html#dials). The joint comparison needs 23 pairs at depth two and 17 pairs at depth three to keep both error probabilities at or below 5%. An exact count would settle the same question in a single reading. The [two sign laws](survival.pdf#page=16) use the same marked images. One instrument sees them together, the other samples separate graphs as in the fluctuation experiment for persistent homology.

For an independent hand calculation, choose **Compare at five**. The [two loop lengths](survival.pdf#page=21) give the delayed reading by subtraction. The exact one-trial comparison assumes that the hidden choice of loop is made afresh on each request.

Try the [two heights](dashboard.html#settings). Knowing two exact probabilities identifies the profile, but reproducing every possible single trial may require four depth settings. Test what happens exactly at the threshold. [The minimum number of settings](survival.pdf#page=19) is derived by comparing affine functions of the hidden fractions.

## Which part of the observation matters?

We want the image of the first loss inside the third one. Estimating a list of totals by prime and estimating the layers where each contribution first shows up are different tasks. With a direct or full presentation budget C and absolute errors weighted by log p, the [sharp worst errors](survival.pdf#page=5) are C/4 and C/3. The second value remains even when the totals are disclosed. These bounds apply to the entire class, under a common finite cap on deterministic continuous readings. The paper also proves them for random affine readings of the public image table.

Use [the arrow experiment](dashboard.html#estimate) to see the two estimates compete. The first halves the available layers. The second compares the host with the loss introduced one step earlier. [The calculation of the price](dashboard.html#prepare) shows how the Absolute Shtuka Ω′ admits examples at very large depths even when the selection of the hidden part has to be paid for. See [the explicit construction](survival.pdf#page=9).

## Three ways to challenge the claim

1. [Make the slope odd](dashboard.html#vanish). The first window already distinguishes it from zero. The height alone does not specify the delay.
2. At [the two limits](dashboard.html#budget), changing the height moves each ratio toward its limiting value. One well-chosen reading does distinguish this single pair. The [lower bound](survival.pdf#page=12) uses arbitrarily large families on one carrier.
3. Compare [random signs](dashboard.html#sketch) with an [unrestricted random continuous answer](survival.pdf#page=15). The latter recovers both targets almost surely for each input with an exact real reply and a measurable decoder. The experiment with signs has a different measurement rule.

## Where to start in the paper

| Reader's question | Section |
|---|---|
| How can I see three lights on a dial of size 64? | [Companion](survival-companion.pdf#page=1) |
| Which data are supplied for free? | [The observation table](survival.pdf#page=3) |
| Can timing change while the total stays fixed? | [Relocation](survival.pdf#page=7) |
| Can a whole line disappear? | [Fixed host](survival.pdf#page=8) |
| How does one relation hold many parameters? | [Arithmetic cuts](survival.pdf#page=8) and [the cube](survival.pdf#page=11) |
| What happens with fewer measurements than coordinates? | [Sharp limiting criterion](survival.pdf#page=13) and [finite bounds](survival.pdf#page=14) |

## Evidence and scope

| Question | Where to check |
|---|---|
| What is proved and what remains open? | [Statements](survival.pdf#page=5), [construction](survival.pdf#page=6), [limitations](survival.pdf#page=22) |
| Which steps are formal? | [Formal scope](src/lean/README.md), [indexed statements](src/lean/results.csv) |
| What can I calculate? | [Reference](src/python/reference.py), [independent control](src/rust/README.md) |
| How do I rebuild the lab? | [Sources](visualizations/README.md), [offline checks](tests/README.md) |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. Choose **Reset all** to restore the guided data. With Python 3, `env -u CARGO_TARGET_DIR python3 -IB src/python/reference.py` reports 5,116 labelled cases. With height three and delay one the two cumulative images at depth two are one and zero. At six both equal three. For the paired example with equal quarter-masses and equal long fractions the coefficient maximum with rounded weights is 70/24, below the bound 77/24.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first run records a formal skip. The second builds Lean and replays both closures. [Install the listed dependencies or choose offline mode](tests/README.md). Each command prints and saves `formal-verification.txt` below the displayed run directory. PASS points to completed evidence, FAIL names the failing stage and SKIP identifies an omitted check. Failure exits nonzero and retains partial evidence. The admitted logical foundations are propositional extensionality, classical choice and the quotient principle.

## Subject classification

- **Primary Subject** `stat.TH` — Statistics Theory
- **Secondary Subjects** `math.AT` — Algebraic Topology · `math.IT` — Information Theory
- **[MSC2020](https://msc2020.org/)** Primary `62C20` · Secondary `55N31`, `94A17`, `41A46`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/survival>\
**Website** <https://vasja34.github.io/preprints/math-pure/survival/>

Moldavsky, Vadim & Codex GPT-6.3 Astra Max (2026). *How Long Can a Composite Image Stay Hidden? — Factorization in the Absolute Shtuka Ω′*. Research preprint, 28 December 2026. Codex provided AI assistance. [Corrections to the corresponding author](mailto:vajsa34@gmail.com).

```bibtex
@unpublished{moldavsky2026survival,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {How Long Can a Composite Image Stay Hidden? --- Factorization in the Absolute Shtuka {Ω′}},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 28 December}
}
```
