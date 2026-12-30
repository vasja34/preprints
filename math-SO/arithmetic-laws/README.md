# [Splitting and Observation:<br>Arithmetic Laws Carried by the Same Splitting Rules][paper]

Vadim Moldavsky & Codex GPT-6.3 Astra Max · [vajsa34@gmail.com](mailto:vajsa34@gmail.com) · [ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)

## Can you get one step to the left?

Draw a dot O and an arrow one step up. A friend gives you a second arrow by applying a rule to the first. The rule respects sums of arrows and can change their lengths. Call one application a turn. Keep both arrows. Join as many whole copies of either arrow as you like. You can reverse them too. Your friend tells you that applying the turn twice would send your first arrow nine steps down.

Can you tell whether your two arrows will reach the dot one step left of O? Make a prediction before you compare the two boards.

![Indigo circles fill every third column on B. Plum squares fill every column on P. The ring marks one step left of O.](visualizations/boards.svg)

On B an upward step turns three left. A right step turns three up. So three left turn nine down. On P an upward step turns one left, and a right step turns nine up. The double turn agrees on both boards. Yet every horizontal trip on B covers a multiple of three columns. On P you can reach every dot.

Why does this matter for **multiplication**? On P you reach the dot (−1, 2) by taking the start twice and its image once. Carry that recipe to a dot one step right. You get two steps right and nine up. That is the product of those two dots. Every dot on P has a unique recipe, and the starting dot says to take one copy. On B, from this start, some recipes are missing.

[Try both boards offline](dashboard.html#question) · [Read the illustrated companion](arithmetic-laws-companion.pdf) · [Research paper][paper]

**Can a walk become multiplication?** [See the result in pictures](dashboard.html#first-reading) or [open the companion with a one-page guide](visualizations/companion-with-guide.pdf). The new opening leaf is numbered i. Printed page numbers in the [original companion](arithmetic-laws-companion.pdf) stay the same.

## Where do the dots come from?

Begin with cards and five reversible trades. Joining piles is the first operation. The grid is a way to record what survives the trades.

| Card | a | b | c | o | f |
| --- | --- | --- | --- | --- | --- |
| Opens into | ao | bo | co | af | bc |
| Steps right | −1 | 1 | 0 | 0 | 1 |
| Steps up | −2 | 1 | 1 | 0 | 2 |

For instance abc folds to o, which can be absorbed into any pile. Thus ab undoes c. Even the neutral class has a nonempty representative. Choose c as the upward step e, and acc as the left step w. If e is the unit, three entries of the multiplication table are settled. **What can go in the fourth?**

| × | e | w |
| --- | --- | --- |
| e | e | w |
| w | w | ? |

Fixing a multiplier must give one list of replacement piles for the five cards. It must work on every input. Open each card once, then replace, or replace first, then open. The resulting letters must agree with their exact multiplicities. This requirement is called **strictness**.

Try c and b on opposite trays. Both gain exactly one o on opening. Their difference stays fixed. It represents w because acc joined to b trades to c. We call such a class **marked**. Try a different pair, cc against ab. Each tray gains two o's and the difference is three upward steps. Reverse the trays and you have a candidate for the box, three reversed steps.

It works. One reversed step fails. Every stationary difference on this sheet has height divisible by three. The [two-tray argument](arithmetic-laws.pdf#page=4) gives the test, and the [replacement lists](arithmetic-laws.pdf#page=10) show how to implement a success. The stronger request for a move whose square reverses each input also fails here, since no square leaves remainder two on division by three.

## What we found

On any mutually reachable binary sheet whose pile classes have a free basis e, w with w marked, **the marked classes are exactly the possible entries for w²**. Each entry gives one multiplication with unit e and strict partial actions. All are associative, commutative and distributive. Even keeping the rules, the unit and both input piles unchanged, we obtain three genuinely different arithmetics on seven names. The [three outputs](arithmetic-laws.pdf#page=11) give different answers even after every class may be renamed.

This is the third article in the Splitting and Observation series. [Foundations](https://github.com/vasja34/preprints/blob/f4310c0cb1872680ba84ea4225e91f8d15f81dc8/math-SO/splitting-and-observation/splitting-and-observation.pdf), Theorems 5.1, 5.3 and 5.5, treats a single signed direction. Here we use the comparison of nonempty piles proved in [Splitting and Observation: The Rules of Splitting, Observation and Counting](https://github.com/vasja34/preprints/blob/b1d942e4a794c6b9733503f482c36efc0d9cf012/math-SO/rules-of-observation/rules-of-observation.pdf), Proposition A.9. Its Proposition B.5 studies a given set of matrices. We derive the set from a sheet and use it to classify products.

The [comparison with earlier work](arithmetic-laws.pdf#page=2) separates graph presentations, stationary quotients and classical quadratic embeddings from the claims here. Requiring the same replacements before trades is decisive. Every additive action would preserve the splitting operation on classes alone, because a pile and its opening already represent the same class.

## Construct a law or inspect a hidden move

| Question | Calculation | Proof and scope |
| --- | --- | --- |
| What do the rules remember? | [Compare two trays](dashboard.html#trays) | [Stationary differences](arithmetic-laws.pdf#page=3) |
| Can I build the list from children alone, once the two basis piles and the request are supplied? | [Enter a sheet](dashboard.html#move) | [Derivation](arithmetic-laws.pdf#page=6) and [six steps](arithmetic-laws.pdf#page=7) |
| Which products are possible? | [Fill the empty box](dashboard.html#box) | [Theorem 4.5](arithmetic-laws.pdf#page=5) and [proof](arithmetic-laws.pdf#page=9) |
| Can a different start rescue a particular move? | [Search every possible tie](dashboard.html#starts) | [Finite search for negative discriminant](arithmetic-laws.pdf#page=13) |
| Which moves can an observer distinguish? | [Shift one hidden output](dashboard.html#hidden) | [Identification with the unit fixed](arithmetic-laws.pdf#page=15) |
| What is the smallest worst bill? | [Omit a question](dashboard.html#price) | [Known and withheld residues](arithmetic-laws.pdf#page=16) |
| Which information survives counting? | [Read an order](dashboard.html#order) and [compare levels](dashboard.html#level) | [A first excess](arithmetic-laws.pdf#page=18) and [limits of finite observations](arithmetic-laws.pdf#page=27) |

The missing information is real. All labelled determinants agree on B and P. For a hidden move we ask whether its image of e, shifted by r copies of e, divides into k copies of one marked class. For the five rules with the given double turn and a bound of three on the horizontal displacement, rows of lengths 3, 6 and 9 suffice to recover a move up to a change of coordinates that fixes the unit and preserves the mark. Here four carefully chosen questions settle the bet at e and identify the entire class of the move. In the worst case all four are necessary. [When do the same questions work for both tasks?](arithmetic-laws.pdf#page=17) A bound of three suffices with the residue supplied. At four the same method can fail. The general minimum cost of full reconstruction is left open.

## Technical abstract

A single sheet of splitting rules can support several multiplications
even after we fix the unit. We find exactly what can fill the last
cell of a multiplication table on two additive generators. The test
compares two piles piece for piece after a simultaneous split.

This third paper in the Splitting and Observation series treats finite,
mutually reachable binary rules. Assume that the classes of nonempty
assemblies have a free integral basis consisting of the chosen unit and
a stationary difference. Multiplication by each class must come from a
substitution commuting with splitting before trades. The square of
the second generator can be any stationary difference. Each answer
gives a unique law, and we construct the substitutions.

Whenever a prescribed trace and determinant are possible, we can choose
an action that generates every class from the unit. A given action with
those same data can fail from every start. Even all labelled determinant
readings can miss the failure. For negative discriminant we recover the
action up to a change of marked basis fixing the unit, using additional
questions about one output. We determine the exact cost of deciding
generation at the unit under a size bound.

## From the claim to the checks

The [main result](arithmetic-laws.pdf#page=5) uses three steps. First [stationarity](src/lean/SplitArithmetic/Charts.lean) singles out a subgroup. Then a [commuting replacement](src/lean/SplitArithmetic/Actions.lean) realizes each admissible partial action using a common [positive correction](src/lean/SplitArithmetic/Buffers.lean). Finally [expansion in the two basis members](src/lean/SplitArithmetic/Corner.lean) forces every product. On the [square sheet](arithmetic-laws.pdf#page=12), where no basis member is marked, merely preserving the subgroup lets through too many matrices.

| Result | Where to inspect the statement | Independent calculation |
| --- | --- | --- |
| A unique law for a marked entry and none outside | [`law_description`, `answer_on_bags`, `forced_laws`](src/lean/SplitArithmetic/Corner.lean) | [Change the rules or the prescribed square](tests/test_construction.py) |
| Positive replacement list on five names | [`Five.checked_move`](src/lean/SplitArithmetic/Witness.lean) | [Every column](src/data/five.csv) |
| Minimum at a given action | [`best_start`](src/lean/SplitArithmetic/Rectangle.lean) | [Descent](src/rust/src/area.rs) and [the full rectangle](src/python/readings.py) |
| Minimum cost of recovering the class at a short bound | [`Cost.short_price`](src/lean/SplitArithmetic/Short.lean) | [Compare the reply strings](dashboard.html#price) |
| Minimum questions for the specified unit | [`Cost.optimum`](src/lean/SplitArithmetic/Decision.lean) and [`Cost.hidden_optimum`](src/lean/SplitArithmetic/Withheld.lean) | [Exact decision trees](src/python/pricing.py) |

In [the formal comparison](src/lean/SplitArithmetic/Blindness.lean), `Five.blue` names board B (indigo circles) and `Five.plum` names board P (plum squares). The letters B and P in the figures identify the same two moves.

The [proof index](src/lean/results.csv) gives the remaining declarations and their printed locations. [Finite controls](src/README.md) check 15 tables with 38,640 data rows by two programs. They check implementations and examples. The proofs of the general assertions have their own [scope and hypotheses](src/lean/README.md).

## Reproduce the results

Extract the whole folder. Open [the Reader Lab](dashboard.html) directly. Keep the two PDFs together for the cross-links. To see the five replacements and then the impossibility, run these separately from this folder with Python 3.12.

```bash
python3 -IB src/python/from_sheet.py a=ao,b=bo,c=co,o=af,f=bc c acc square 3
python3 -IB src/python/from_sheet.py a=ao,b=bo,c=co,o=af,f=bc c acc square 1
```

The first returns level 3, offset 5 and first output column (11, 8, 1, 10, 5). The first c count before correction is −4. Four copies leave it zero. The second request exits with code 1 and reports impossibility. These calculations do not compile the proofs.

After installing the [prerequisites](tests/README.md), including the pinned Lean packages, choose the quick check or the complete check.

```bash
bash src/verify_results.sh --quick --offline
bash src/verify_results.sh --offline
```

The first command skips formal verification. The second builds the proofs and replays both import roots. Read the printed report and the saved `formal-verification.txt` beside `stages.tsv` in the fresh run directory. A failed check leaves a partial report and a nonzero exit. The [test guide](tests/README.md) explains how to trace each verdict.

## Subject classification

- **Primary Subject** `math.RA` — Rings and Algebras
- **Secondary Subjects** `math.NT` — Number Theory · `math.CO` — Combinatorics
- **[MSC2020](https://msc2020.org/)** Primary `16S50` · Secondary `20M14`, `15B36`, `11E16`, `16H15`, `68Q25`

## Citation and corrections

**GitHub** <https://github.com/vasja34/preprints/tree/main/math-SO/arithmetic-laws>\
**Website** <https://vasja34.github.io/preprints/math-SO/arithmetic-laws/>\
**DOI** <https://doi.org/10.5281/zenodo.25794293>

Vadim Moldavsky & Codex GPT-6.3 Astra Max. *Splitting and Observation: Arithmetic Laws Carried by the Same Splitting Rules*. Research preprint, 2026. With the illustrated companion *Can One Piece Reach the Whole Grid?* Codex provided AI assistance. The ORCID identifies Vadim Moldavsky, the corresponding author. Send corrections to [vajsa34@gmail.com](mailto:vajsa34@gmail.com).

```bibtex
@misc{moldavsky2026arithmetic,
  doi = {10.5281/zenodo.25794293},
  author = {Moldavsky, Vadim and {Codex GPT-6.3 Astra Max}},
  title = {Splitting and Observation: Arithmetic Laws Carried by the Same Splitting Rules},
  year = {2026},
  url = {https://vasja34.github.io/preprints/math-SO/arithmetic-laws/},
  orcid = {https://orcid.org/0009-0003-6223-4785},
  note = {Research preprint. ORCID for Vadim Moldavsky. Codex provided AI assistance.}
}
```

[paper]: arithmetic-laws.pdf
