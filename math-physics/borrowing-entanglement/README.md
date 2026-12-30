# [What Does It Cost to Borrow Entanglement?<br>Sharp Asymptotics of Catalytic Weight Replication](borrowing-entanglement.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you split every square and keep the same list?

Draw four squares of side ½. Replace each by two squares of half its area. Now match old sides to new ones, longest first, filling empty positions with zeros. Does the match improve if you start with a million equal squares?

![Four equal sides and four zeros above eight hatched sides. Only the first four columns contribute to the overlap.](visualizations/split.svg)

Multiply the two sides in each column, then add. Each new side is $1/(2\sqrt2)$. Four products contribute, giving overlap $1/\sqrt2$. A million equal squares give exactly the same answer. Change the four old sides to the shifted sine list and the overlap rises to 0.876029. [Switch lists in the lab](dashboard.html#question).

## What we found

Two laboratories can borrow a prescribed pure entangled pair and return their shared catalyst with an error that decreases as its size grows. The best leading error is the target entropy in nats times π divided by the logarithm of the allowed rank. One list works for all targets of bounded rank. If the laboratories bring an input pair, the entropy difference takes over. When it vanishes, higher moments tell us how quickly the error can still fall.

[Research PDF](borrowing-entanglement.pdf) · [Illustrated companion](borrowing-entanglement-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv) · [Reproduce the results](tests/README.md)

## Try it on paper

Choose old sides A = 4/5 and B = 3/5. The input pair has areas (1, 0). The desired pair has areas (3/4, 1/4). Would you pair the second old side with A2? Compare its square 4/25 with the square of B1, which is 27/100.

| Rank | Old side | Winning label | New side |
|---|---|---|---|
| 1 | 4/5 | A1 | $2\sqrt3/5$ |
| 2 | 3/5 | B1 | $3\sqrt3/10$ |
| 3 | 0 | A2 | 2/5 |
| 4 | 0 | B2 | 3/10 |

The overlap is $\sqrt3/2$. The last two rows contribute $1/4$ of squared distance, out of $2-\sqrt3$ in total.

| Input | Prediction | Exact observation | What it tells us |
|---|---|---|---|
| Two equal areas | The first two labels might stay A1 and B1 | A1 and A2 lead, overlap $28/(25\sqrt2)$ | The matching changes with the target |
| Areas (16/25, 9/25) | The middle positions are ambiguous | A2 and B1 both equal 12/25 | Break ties by position, then by branch |
| Areas (5/4, −1/4) | The sum is one | Rejected before taking square roots | Each area must be nonnegative |

[Work the example](borrowing-entanglement-companion.pdf#page=4) · [Change either list and reset](dashboard.html#match) · [Test the exact equal-entropy pair](dashboard.html#orders)

## Construction algorithm

The parties know the rank budget first. Each can later choose local coordinates using both spectra. At rank one use the singleton. For larger ranks take the sine of π times $(\log i+2)/(\log n+2)$, divide by $\sqrt i$ and set the final side exactly to zero before normalizing the list. Pad the two area lists to equal length, form all side times square-root products, sort, pair equal ranks and accumulate overlap and squared differences. Take one square root at the end. [Derivation](borrowing-entanglement.pdf#page=4) · [Construction](borrowing-entanglement.pdf#page=6) · [Worked cases](borrowing-entanglement.pdf#page=7)

With [Python and NumPy](tests/README.md) active, run

```bash
python3 src/python/reference.py --example
```

The last line is `d=0.517638090 F=0.866025404 squared_error=0.267949192`. This evaluates one catalyst. The [finite tree calculation](borrowing-entanglement.pdf#page=24) optimizes over all lists for uniform copies at powers of their multiplicity.

## Why it matters

In a pure-state protocol with clean local registers, neither party may send a message or discard a system. The whole output is scored. For worst-case borrowing from an alphabet of size $m>1$, the least rank budget has logarithm asymptotic to $\pi\log(m)/\varepsilon$. This tells a protocol designer how rank grows at high accuracy. At moderate sizes compare actual lists. In [the eighteen-box experiment](dashboard.html#orders) the better asymptotic power loses at 4096 places.

## What the shtuka contributes

The motivating rank question asks for a common ordering of replicated layers across several columns. Choosing a different ordering for each column can change their joint image. The [angle estimate](borrowing-entanglement.pdf#page=19) gives a sufficient finite test under specified Gaussian measurements. At four columns and tolerance 0.20, the shifted sine bound is 0.241887 for 256 places and 0.187080 for 4096. The first leaves the decision open. The entropy theorem is independent of the existence of any marked tower. The aligned event example allows masks depending on the original events. Optimality under full relabelling invariance is open.

## What was known and what changes here

| Earlier result | Comparison | Status |
|---|---|---|
| [van Dam and Hayden, 2002](https://arxiv.org/abs/quant-ph/0201041) | Harmonic amplitudes give universal borrowing | Starting example |
| [Leung and Wang, v2, equation (9) and Sections 5–6](https://arxiv.org/abs/1311.6842v2) | Sorted overlaps and the distinction between universal and target-specific rates | Alignment rederived in the [physical model](borrowing-entanglement.pdf#page=3) |
| [Goyal, Theorem 1 and Section 7](https://raw.githubusercontent.com/dvgyl/math-and-theory/35f81bf23648b1b12fc9388e0b2c177c7f443298/papers/physics/universal-embezzlement/manuscript.pdf) | A universal tent construction already gives inverse-square-log overlap loss | The proposed distinction is the sharp coefficient, matching converse and cancellation for two spectra |
| [George and Chitambar, Section VI](https://arxiv.org/abs/2301.04735) | Comparison of two spectra without communication | The [moment hierarchy](borrowing-entanglement.pdf#page=14) concerns the global Hilbert error |
| [Zanoni, Theurer and Gour, Theorem 2](https://arxiv.org/abs/2303.17749v3) and [Blanchi, Section 1](https://hexagonmath.org/pdf/2612.03051v1) | Communication or majorization with different return requirements | Distinct operational problems |

Priority unresolved. [Full comparison and sources](borrowing-entanglement.pdf#page=3). The sharp coefficient beyond the first moment remains open.

## Technical abstract

How accurately can two laboratories borrow an entangled pair while returning their shared catalyst? We measure the error of the entire pure output after local isometries and phase alignment. For catalyst Schmidt rank at most $n$, the least Euclidean error is $\pi H/\log n+O_m((\log n)^{-3/2})$, where $H$ is the entropy in nats of the target's squared Schmidt coefficients. One shifted sine list attains this estimate uniformly on the closed simplex of $m$ entries.

If an input pair is supplied, the absolute entropy difference replaces $H$. A bounded tangent test gives the converse and determines the limiting distribution of log masses at optimality for a nonzero gap. For unequal sorted spectra, the first unequal moment of information determines the optimal power of $1/\log n$. The smallest alphabet for order $k$ has $k+1$ entries. One list per alphabet size and budget attains the correct power for every fixed pair. For a vanishing bias at a fair binary input, choosing the list in advance costs a factor of $\sqrt n$ at fixed rank. Uniform copies also yield a Gaussian rank bound.

**The main result is [Theorem 1.1](borrowing-entanglement.pdf#page=2) on page 2.**

1. [Sort the Schmidt lists](borrowing-entanglement.pdf#page=3) and account for every register.
2. [Test log masses](borrowing-entanglement.pdf#page=7) with a bounded tangent to force the lower bound.
3. [Count entries above a threshold](borrowing-entanglement.pdf#page=13). Subtract the two predictions at the same rank before taking the norm. This step recovers a difference of means.

The main theorem uses no theorem from an earlier article in this series. A single optimal doubling limit cannot replace both hypotheses of [two-scale rigidity](borrowing-entanglement.pdf#page=23). The dyadic list retains a tripling error close to 0.169714.

## Proof and computation

| Printed claim | Source or declaration | Scope | Cross-check |
|---|---|---|---|
| [Main estimate](borrowing-entanglement.pdf#page=2) | [uniform_entropy_estimate](src/lean/Borrowing/Uniform.lean) | All pairs at fixed alphabet size, log rank at least 56 | [Explicit product expansion](src/python/reference.py) |
| [Finite transport](borrowing-entanglement.pdf#page=10) | [finite_transport](src/lean/Borrowing/Transport.lean) and [positive_allocation](src/lean/Borrowing/CappedFlow.lean) | Marginals, completion and cap. Sampling and continuous remainder are on paper | [Derivative checks](src/python/checks/allocation.py) |
| [Moment orders](borrowing-entanglement.pdf#page=14) | [hierarchy](src/lean/Borrowing/Hierarchy.lean) | First unequal information moment for fixed distinct spectra | [Independent roots](src/python/checks/positions.py) |
| [Mixed tower](borrowing-entanglement.pdf#page=25) | [expected_strict](src/lean/Borrowing/Surface.lean) | Kernel comparison under integrability and positive box mass. Geometry and limiting law are on paper | [Two quadratures](src/python/checks/tower.py) |

The [proof guide](src/lean/README.md) explains the exact scope of the [index](src/lean/results.csv). External implementations are installed as dependencies and retain their own licences, including [Lean](https://github.com/leanprover/lean4/blob/v4.37.1/LICENSE) and [Mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/LICENSE). The supplied computations and mathematical notes belong to this research project. No third-party paper is bundled.

## Reproduce the results

Extract the entire folder. Open [dashboard.html](dashboard.html) locally. No server is required. From the folder, with Bash, Python 3.12, Rust, Chromium and the pinned Lean toolchain available, run either command below. The [test guide](tests/README.md) gives offline setup, focused commands, numerical ranges and tolerances.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

Quick mode omits compilation and kernel replay. The full run builds from source and replays two import roots. Both print and save `formal-verification.txt` beside `stages.tsv` under the run directory announced at startup. A PASS requires a completed check with matching evidence. FAIL names the diagnostic and log, exits nonzero and preserves the partial report. SKIP names the mode or unmet prerequisite. Allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. A successful run certifies the indexed Lean terms. Reading the definitions and comparing them to the intended problem remains essential.

## Subject classification

- **Primary Subject** `quant-ph` — Quantum Physics
- **Secondary Subjects** `math.IT` — Information Theory · `math.CA` — Classical Analysis and ODEs
- **[MSC2020](https://msc2020.org/)** Primary `81P45` · Secondary `94A17`, `26D15`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-physics/borrowing-entanglement>\
**Website** <https://vasja34.github.io/preprints/math-physics/borrowing-entanglement/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *What Does It Cost to Borrow Entanglement? Sharp Asymptotics of Catalytic Weight Replication*. Research preprint, 22 December 2026. Codex provided AI assistance. Send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com), with the equation or input, tool version and observed result.

```bibtex
@unpublished{moldavsky2026borrowing,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {What Does It Cost to Borrow Entanglement? Sharp Asymptotics of Catalytic Weight Replication},
  year = {2026},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint, 22 December. Codex provided AI assistance}
}
```
