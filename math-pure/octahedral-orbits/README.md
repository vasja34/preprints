# [Three Square Tests Determine Relational Complexity<br>in the Octahedral Actions of PGL₂(p)](octahedral-orbits.pdf)

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Does a fifth person have a chance?

Write four requests on four cards. Each asks you to move a point to its target. Hide one card. A friend shows you a single motion that works for all three visible cards. Try the other three ways of hiding one card. A different friend succeeds each time. Can you bet on finding **one motion for all four**?

![Four rows each miss a different card. Testing all motions instead leaves 24, then 4, then just the identity, then none.](visualizations/witnesses.svg)

Hide card 2 and row $a$ wins. Show all four and each row loses once. A fifth motion could still work. Here is the decisive count. Keeping the last point fixed leaves as many choices as orienting a cube, six choices of top times four of front. Keeping the next point fixed leaves four. One further request leaves only the identity. The first card asks for a change. The identity fails.

At the prime $13$ this happens with actual motions on $91$ points. Change the arithmetic to $173$. Now **no** four cards in this action can produce that failure. Both systems leave 24 symmetries after one point is fixed. Why do triples settle the larger example?

[Try the cards](dashboard.html#question) · [Illustrated companion](octahedral-orbits-companion.pdf) · [Research PDF](octahedral-orbits.pdf) · [Proof index](src/lean/results.csv) · [Run the checks](tests/README.md)

## What we found

Take a prime $p>7$ congruent to $3$ or $5$ modulo $8$. The prime determines whether triples recognize every orbit of ordered lists in this family. Square the remainders and look for $3$, $5$ and $-7$. If any occurs, we can construct four cards that defeat every common motion. If all three are absent, triples always suffice, even on very long lists. Pairs can still fail. This settles which of the two known bounds is sharp for each allowed prime and gives a counterexample to Hudson's prediction at $173$.

## Try it on paper

At $13$ the squares of $0$ through $6$ give $0,1,4,9,3,12,10$. The rest repeat the same values. Which number permits the four-card trick? Before trying $43$, predict what a rule using only $3$ and $5$ would say.

| Input | Which test matters? | Exact observation | Consequence |
|---|---|---|---|
| $13$ | First | $4^2=13+3$ | Four are necessary |
| $19$ | Second | $9^2=4\cdot19+5$ | Four are necessary |
| $43$ | Last | $6^2=43-7$ | A two-test rule fails |
| $173$ | All three | Raising to power $86$ gives $172$ each time | Three suffice |
| $283$ | Sign | $63^2\equiv7$ but $-7$ is missing, as are $3,5$ | Three suffice |
| $187$ | Primality | $11\cdot17=187$ | Reject before using the rule |

## From observations to a decision

An orbit is the set of lists you get by applying one group element to all positions. A different element may answer each local test. The [transfer theorem](octahedral-orbits.pdf#page=3) explains how the joint requests of *Splitting and Observation* become a precise question about one action. The witness is a group element. A request specifies a point and its prescribed image. The common-witness principle is the methodological connection to the wider research programme. The proof uses no assumption about an absolute shtuka.

Start with the [derivation](octahedral-orbits.pdf#page=3). If triples ever fail, a shortest failure gives four group elements with a special pattern of agreement. Excluding this pattern at once rules out failures of **every** length. To force failure, each construction separately rules out all other candidates. See [the example](octahedral-orbits.pdf#page=11) and [the last rejection by hand](octahedral-orbits-companion.pdf#page=4).

The [algorithm](octahedral-orbits.pdf#page=4) reads the bits of a prime $p>7$ and keeps the remainder modulo $840$. Require remainder $3$ or $5$ modulo $8$. If the remainders modulo $12,5,7$ belong respectively to $\{5,7\},\{2,3\},\{3,5,6\}$, return three. Otherwise return four. No points, orbit list or choice of stabilizer are needed. A conjugator lets us move the model certificate to a specified copy. Determining arity does not compute a transporter for arbitrary input lists.

[Change the prime](dashboard.html#prime), check the intermediate remainders, try the rejected case above, then reset. From this directory run

```bash
python3 -IB src/python/reference.py 13 173
```

Expect `RC=4` and `survivors=(24, 4, 1, 0)` at $13$, then `RC=3` and no root at $173$. The calculator stops at one million. The proof treats unbounded primes.

## What was known

| Precedent | Scope here |
|---|---|
| [Domokos and Szabó, Lemma 4.1](https://arxiv.org/pdf/0911.0404v2) and [Berge–Duchet as stated in Theorem 2.1](https://arxiv.org/pdf/2201.12610v1) | Transporters and the finite Helly criterion. We use the requests of one fixed action. |
| [Hudson, Theorem 7.4.1 and Conjecture 7.4.2](https://arxiv.org/pdf/2607.20295v1) and [thesis, Conjecture 8.4.2](https://pure.southwales.ac.uk/ws/portalfiles/portal/13218635/Scott_Hudson_PhD_thesis.pdf) | The interval from three to four is proved there. The universal value four is conjectural there and refuted here. |
| [Huang and Roney-Dougal, Theorem 2](https://arxiv.org/pdf/2605.16032v1) | They exclude diagonal type. This classification concerns one almost simple family. The general primitive classification remains open. |

## Technical abstract

Three square tests decide whether triples determine every orbit of ordered tuples in a family of primitive actions. For a prime $p>7$ with $p\equiv3,5\pmod8$, let $J$ be any subgroup of $\mathrm{PGL}_2(\mathbb F_p)$ isomorphic to $S_4$. On the left cosets of $J$ and on its conjugacy class, the relational complexity is three exactly when $3,5,-7$ are all nonsquares modulo $p$. Otherwise it is four. The first prime in this family for which triples suffice is $173$. The resulting action of degree $215\,731$ disproves Hudson's conjecture that four positions are always necessary. We study the transformations matching all but one position in a minimal failure. A Gram determinant fixes the square of one unknown coordinate of the fourth transformation. An integer calculation valid in every admissible characteristic leaves just three possible obstructions. Conversely, a square root of any one of the three numbers yields two quadruples in distinct orbits whose corresponding triples lie in the same orbits. We formalize the classification in Lean.

[Theorem 3.1](octahedral-orbits.pdf#page=2) gives the classification. The proof [identifies the model](octahedral-orbits.pdf#page=5), [excludes all remaining faces when the three roots are absent](octahedral-orbits.pdf#page=8) and [builds an obstruction from each available root](octahedral-orbits.pdf#page=9).

## Proof and computation

All declarations below have namespace `Klein`. The [full index](src/lean/results.csv) maps each indexed declaration to a printed section, source line and proof root.

| Claim | Lean entry | Check or boundary |
|---|---|---|
| [Transfer](src/lean/Klein/Action.lean) | `rc_iff_sufficient`, [`sufficient_iff_interpolates`](src/lean/Klein/Observation.lean) | Sufficiency implies interpolation for a finite request set. Values may repeat. |
| [Uniform exclusion](src/lean/Klein/Family/Upper.lean) | `Family.upper` | All eligible primes with three nonsquares. Compare the integer search in `gram.py`. |
| [Three constructions](src/lean/Klein/Family/Boundary.lean) | `Family.square_obstruction` | Both choices of each root. Compare direct quaternion multiplication. |
| [Classification](src/lean/Klein/Family.lean) | `pgl_s4`, `octahedral_exists` | An arbitrary copy and existence. Extension fields and PSL₂(p) lie outside this classification. |
| [Counterexample](src/lean/Klein/Hudson.lean) | `Oct.full_statement`, `not_hudson742` | Both domains at $173$. The independent matrix search is a finite control. |

Two [explicit formal statements](src/lean/Klein/Reader.lean) pin down the map on cosets and the six lifts of a certificate. See the [proof guide](octahedral-orbits.pdf#page=13) for their exact scope.

## Reproduce the results

Open `dashboard.html` locally or use the [requirements and commands](tests/README.md). Run from this directory.

```bash
bash src/verify_results.sh --quick
bash src/verify_results.sh
```

The quick mode checks sources, Python and the offline page and reports formal verification as SKIPPED. The full mode adds a clean Lean build, axiom checks and two kernel replays. The terminal report is saved as `formal-verification.txt` beside `stages.tsv` in the run directory printed at startup. Each PASS names its evidence, each FAIL identifies a diagnostic and each SKIP records a mode or unmet prerequisite. A failure returns nonzero and leaves a partial report. See the [formal scope](src/lean/README.md) for the allowed axioms and pinned dependencies.

## Subject classification

- **Primary Subject** `math.GR` — Group Theory
- **Secondary Subjects** `math.CO` — Combinatorics · `cs.LO` — Logic in Computer Science
- **[MSC2020](https://msc2020.org/)** Primary `20B15` · Secondary `20G40`, `11A15`, `68V15`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-pure/octahedral-orbits>\
**Website** <https://vasja34.github.io/preprints/math-pure/octahedral-orbits/>\
**DOI** <https://doi.org/10.5281/zenodo.25875597>

Moldavsky, Vadim and Codex GPT-6.3 Astra Max (2027). *Three Square Tests Determine Relational Complexity in the Octahedral Actions of PGL₂(p).* Research preprint. Codex provided AI assistance. Please send corrections to [Vadim Moldavsky](mailto:vajsa34@gmail.com) with the theorem or the failing input.

```bibtex
@misc{Moldavsky2027Octahedral,
  doi = {10.5281/zenodo.25875597},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Three Square Tests Determine Relational Complexity in the Octahedral Actions of {PGL}$_2$(p)},
  year = {2027},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint},
  url = {https://vasja34.github.io/preprints/math-pure/octahedral-orbits/}
}
```
