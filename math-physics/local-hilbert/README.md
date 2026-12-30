# [No Uniform Hilbert Embedding for Marked Balls<br>of an Absolute Shtuka — Sharp Bounds for Prescribed Pairs](local-hilbert.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you keep eight pairs far apart?

Make sixteen cards with four bits each. Write the bits in a square, with top row **a b** and bottom row **c d**. Flipping the two diagonal bits a and d gives each card its partner. Put a dot for every card anywhere in ordinary space. You may add as many coordinates as you like.

There is one rule. Choose one or both rows and one or both columns. Flipping all the crossings must move the dot by at most one unit. Can you keep **every** partner distance greater than √2?

Try six yes-or-no questions. Read **a, a+c, d, b+d, a+b, c+d**, adding bits without carries. Two ones give zero. How many answers change if you flip a alone? What if you flip both a and d? Make a prediction before counting. A 1 in the figure means the answer changed.

![The top left move changes answers 1, 2 and 5 in the circle row. The prescribed diagonal changes all six in the square row. Dividing the counts by three gives squared lengths 1 and 2.](visualizations/signs.svg)

The top left bit changes three answers. Flipping all four changes only the first and third. Give each answer a coordinate, +1 for zero and −1 for one, then divide every coordinate by 2√3. One change contributes exactly 1/3 to squared distance. The four single bits in reading order change 3, 2, 2 and 3 answers. Each row or column changes three, and the whole square changes two. So every legal move has squared cost at most one. The diagonal costs 6/3 = 2 in squared distance.

Can any other drawing beat it? Keep b and c fixed. Join the dots in order 00, 10, 11, 01 on the two diagonal bits. The four squared sides of this quadrilateral add to at most four. Subtract the two squared diagonals. What remains is four times the squared distance between the diagonal midpoints, as you can check by [expanding the squares](local-hilbert-companion.pdf#page=1). At least one squared diagonal is at most two. The other may be larger. For bigger cards [a count of sign changes](dashboard.html#changes) replaces this four-dot calculation.

## What we found

Every open ball in the marked part of a numerical absolute shtuka contains Euclidean balls of every finite dimension. Even one inner sphere defeats any attempt to record and recover all its points in Hilbert space with uniform control. One may choose how to pair the cards before the recording. As the cards grow, some partners have arbitrarily close records although their original separation stays fixed. The sharp bound concerns a prescribed matching. The starting card of the close pair may depend on the recording.

[Research PDF](local-hilbert.pdf) · [Illustrated companion](local-hilbert-companion.pdf) · [Explore offline](dashboard.html) · [Proof index](src/lean/results.csv)

## Try it on paper

Take a zero card. A 1 in the answer string below means a change. Before reading the third column, add the two answer strings for the top row bit by bit.

| Cells flipped | Answers changed | Squared distance | Role |
|---|---|---|---|
| Top left | 110010 | 3/3 = 1 | Allowed |
| Top right | 000110 | 2/3 | Allowed |
| Both on top | 110100 | 3/3 = 1 | Allowed |
| All four | 101000 | 2/3 | Allowed even though both diagonal cells change |
| Main diagonal | 111111 | 6/3 = 2 | Prescribed partner |
| None | 000000 | 0 | Same card |

Recording just the two diagonal cells fails. Flipping all four bits is legal and would cost two in squared length. Try a card with a different first bit in [Six answers](dashboard.html#question). The initial answers change, while the costs depend only on the move.

## Construction algorithm

Choose a finite presentation of the centre. The [derivation](local-hilbert.pdf#page=4) takes 2k unused binary sites and forms the answer x + By for each binary k by k matrix B. Two questions at rank difference r have k − r common bits after a joint relabelling. The [complete algorithm](local-hilbert.pdf#page=6) scales each card to radius δ, adds the given centre and pairs cards by a chosen invertible shift. Each squared distance is 2δ²r/k. See the [worked examples](local-hilbert.pdf#page=16).

An optional test takes a supplied origin-based signed frame. It asks for the squared radius and both squared distances per axis. First require opposite readings to cancel. Then test the residual. A [genuine two-bit point](local-hilbert.pdf#page=10) shows why the residual alone can mislead.

## Why it matters

In metric geometry, many perfectly Euclidean pieces need not provide a single uniformly controlled system of coordinates. Here even a predetermined matching detects the failure. The sharp constants say how much a finite recorder can protect, and the [finite-state bound](local-hilbert.pdf#page=15) shows why an increasing number of quantum levels does not rescue two common moduli in trace distance. An individual finite code can still work well.

## What the shtuka contributes

The construction lives in the finite-support marked image of one numerical arithmetic witness. [First-layer rank comparison](local-hilbert.pdf#page=3) recovers the ruler at any one prime after intersecting rational cuts. [Independence of the generated systems](local-hilbert.pdf#page=4) keeps distances unchanged through a chosen centre. Without a finite presentation the supply of fresh sites is no longer justified by this argument. The inequality for arbitrary recordings of binary matrices is independent of these arithmetic hypotheses.

## What was known and what changes here

| Earlier result | What we use or add | Status |
|---|---|---|
| [Numerical absolute shtukas, 21 December 2026, Theorem 1.1, p. 2](https://github.com/vasja34/preprints/blob/7e3becf613dc805632721f4dff26be4e7a24e830/math-pure/absolute-shtuka/absolute-shtuka.pdf) | One realized arithmetic system at all primes | [Prior input](local-hilbert.pdf#page=3) with its original credit |
| [Symplectic tomography, 21 December 2026, Lemma 10.1, pp. 15–16](https://github.com/vasja34/preprints/blob/7e3becf613dc805632721f4dff26be4e7a24e830/math-pure/symplectic-tomography/symplectic-tomography.pdf) | Signed axes through the origin. We place arbitrary centred flats and simultaneous matrix tables | [Placement](local-hilbert.pdf#page=5) |
| [Hexagon 2612.01168v1, Propositions 3.1–3.2, p. 14](https://hexagonmath.org/pdf/2612.01168v1#page=14) | The earlier sharp comparison averages over all invertible shifts and all short steps. Our bound fixes the shift and caps short lengths | [Comparison](local-hilbert.pdf#page=2) and [prescribed matching](local-hilbert.pdf#page=8) |
| [Notik, Lemma 6 and Theorem 7, p. 7](https://hexagonmath.org/pdf/2612.03160v1#page=7) | Known distortion of the square-root metric. The rank average allows the shift to vary | [Older constant](local-hilbert.pdf#page=11) and [different objectives on fixed shifts](local-hilbert.pdf#page=13) |
| [Tomar, Theorem 5.3 and Lemma 5.4, p. 17](https://hexagonmath.org/pdf/2612.00227v2#page=17) | A coarse obstruction on average for a countable space. Here the radius is fixed in one marked sphere | [Uniform collapse](local-hilbert.pdf#page=9) |
| [Powers and Størmer, 1970](https://doi.org/10.1007/BF01645492) | The classical trace comparison is proved here in the needed finite form | [Square-root inequalities](local-hilbert.pdf#page=15) |

The earlier averaged bound with our placement already suffices for a qualitative obstruction. The [family estimate](local-hilbert.pdf#page=11) and [three-shift optimum](local-hilbert.pdf#page=12) concern named directions. We make no claim of exhaustive priority. At the largest size, the [bipartite signs](local-hilbert.pdf#page=11) give equality for any admissible family.

## Technical abstract

Every open ball in the marked part of the numerical absolute shtuka Ω′ contains Euclidean balls of every finite dimension. Yet no positive-radius sphere about a marked point embeds uniformly into Hilbert space. On one such sphere, fresh binary coordinates realize all binary k × k matrices, with distance proportional to the square root of the rank of their difference. Adding any prescribed invertible matrix pairs points at a distance independent of k.

For any Hilbert-valued map taking every rank-one step to length at most one, the mean squared image length in that matching is at most 4(N−1)/(N+2), where N = 2^k. One finite map attains equality on every pair in the matching. A bound for additive families is sharp when the inverses with zero form a subspace. For three specified shifts at k = 4, the greatest possible mean and minimum squared lengths over all bases and these shifts are different. Their respective values are 55/24 and 265/116. The proof counts changes of parity signs. The obstruction extends to finite density matrices with dimension-independent control in trace distance.

**The main result is [Theorem 1.1](local-hilbert.pdf#page=2).** The [fixed sphere](local-hilbert.pdf#page=5) keeps partner distances at √2 δ. [Projection counts](local-hilbert.pdf#page=7) and a [Walsh expansion](local-hilbert.pdf#page=8) bound their recorded mean square separately for each shift. [Uniform continuity](local-hilbert.pdf#page=9) then defeats the proposed decoder.

## Proof and computation

| Printed claim | Lean starting point | Assumptions and comparison |
|---|---|---|
| [Theorem 1.1](local-hilbert.pdf#page=2) | [Witness.lean](src/lean/LocalHilbert/Witness.lean) · `shtuka`, `same_ball` | Numerical witness, finite support, positive radius. An extension requires a dense isometry |
| [Theorem 7.5](local-hilbert.pdf#page=8) | [Tail.lean](src/lean/LocalHilbert/Tail.lean) · `prescribed_mean` and [Sharp.lean](src/lean/LocalHilbert/Sharp.lean) · `sharp` | Full rank-one cap. Try `match 2 9` for the value 2 |
| [Theorem 9.3](local-hilbert.pdf#page=11) | [Bundles.lean](src/lean/LocalHilbert/Bundles.lean) and [Subspace.lean](src/lean/LocalHilbert/Subspace.lean) | Full rank off zero. Additivity of the inverse set suffices for equality |
| [Proposition 10.2](local-hilbert.pdf#page=12) | [Strict.lean](src/lean/LocalHilbert/Strict.lean) · `strict_mean`, `strict_sharp` | 35 short tests and 105 signs. Try `strict` for 35/18 |
| [Theorem 11.1](local-hilbert.pdf#page=13) | [FourOptima.lean](src/lean/LocalHilbert/FourOptima.lean) and [FourPlane.lean](src/lean/LocalHilbert/FourPlane.lean) | The best mean is 55/24, the best guarantee is 265/116. [A failed shortcut](local-hilbert.pdf#page=14) gives 105/46 |
| [Proposition 12.2](local-hilbert.pdf#page=15) | [States.lean](src/lean/LocalHilbert/States.lean) · `any_dimension` | Finite states, common control. The tests include noncommuting projections |

## Reproduce the results

Open [dashboard.html](dashboard.html) locally. See the [test guide](tests/README.md) for prerequisites and the [formal guide](src/lean/README.md) for exact scope. From the article folder run these focused examples with Python 3.12.

```bash
python3 -IB src/python/reference.py match 2 9
python3 -IB src/python/reference.py plane 25 20 32 18 34
python3 -IB src/python/reference.py strict
python3 -IB src/python/reference.py four
python3 -IB src/python/reference.py scale 1 1/8
```

Expect squared length 2, coordinates (3, 4) with zero residual, optimum 35/18, gap 5/696 and first certified order 129. These checks omit the general proof. The [driver](src/verify_results.sh) offers separate paths.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The first runs the non-compiling proof-source checks, exact computations, Rust controls and reader tests. Its formal result is **SKIPPED**. The second adds a clean project build, audits, negative controls and two fresh kernel replays. Use `--lean` for the formal path alone. Add `--offline` with the dependencies prepared. Each run prints a directory under `$XDG_CACHE_HOME/absolute-shtuka/local-hilbert/runs/` (default cache `~/.cache`). Read its `formal-verification.txt` and `stages.tsv`. Only a successful complete or formal-only report confirms the Lean statements. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. The interpretation, priority and software remain separate review questions.

## Subject classification

- **Primary Subject** `math.FA` — Functional Analysis
- **Secondary Subjects** `math.MG` — Metric Geometry · `quant-ph` — Quantum Physics
- **[MSC2020](https://msc2020.org/)** Primary `46B85` · Secondary `51F30`, `05B25`, `81P45`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-physics/local-hilbert>\
**Website** <https://vasja34.github.io/preprints/math-physics/local-hilbert/>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *No Uniform Hilbert Embedding for Marked Balls of an Absolute Shtuka — Sharp Bounds for Prescribed Pairs*. Research preprint, 27 December 2026. Codex provided AI assistance. The ORCID identifies Vadim Moldavsky. Send corrections to [vajsa34@gmail.com](mailto:vajsa34@gmail.com).

```bibtex
@misc{MoldavskyHilbert2026,
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {No Uniform {Hilbert} Embedding for Marked Balls of an Absolute Shtuka --- Sharp Bounds for Prescribed Pairs},
  year = {2026},
  note = {Research preprint, 27 December. Codex provided AI assistance},
  orcid = {https://orcid.org/0009-0003-6223-4785}
}
```
