# Five comparison problems

These are the statements discussed in the research paper, §§2 and 9. This note reproduces the hypotheses relevant to comparison and the earlier conclusions for orientation. Earlier results here do not serve as axioms or premises for the article. Names in quotation blocks identify earlier formulations. Use [the index](results.csv) to locate the actual proofs imported in this edition.

## Comparing intervals after synchronized closure

Vadim Moldavsky and Codex GPT-6.3 Astra Max, [*Absolute Shtukas over Spec ℤ: Which Data Determine the Object?*](https://github.com/vasja34/preprints/blob/9820054b3c83d735004658afd6df16c484efe1ab/math-pure/absolute-shtuka/absolute-shtuka.pdf), research preprint, 21 December 2026. Theorems 1.2–1.4, p. 3, and 12.1, p. 22 of the linked 38-page text. See [the nested dyadic formulation](https://github.com/vasja34/preprints/blob/9820054b3c83d735004658afd6df16c484efe1ab/math-pure/absolute-shtuka/src/lean/AbsoluteShtuka/Recognition/Thresholds.lean#L80-L102) at lines 80–81, 94–95 and 100–102. In that problem the presentations must satisfy the verification, generation and rigidity hypotheses there. They include the marked rational and local data, the two local families, specified Frobenius structure, limits and compatibility of the comparison with the gluing data.

Start with two such verified presentations. Take the least simultaneous relation containing the designated data and closed under the specified operations, including the full local top, linear preimages and synchronized limits. If two pairs of related unary objects are nested in the same direction on both sides, compare their directed lengths by **upper** tests at all thresholds `m/2ⁿ` with natural `m,n`. Do this in the rational sort and at every prime in both the integral and residue sorts. Require agreement in both directions on every such test. The conclusion is unique isomorphism in that marked comparison problem, with the converse.

The following earlier statement excerpts specify the direction of the comparisons. The names in this block belong to that result. The three components `r`, `l` and `s` are the rational, local and residue relations. `P.link` relates the two named arguments in one component. `threshold m n` is `m/2ⁿ` as a nonnegative extended real.

```text
def Nested : Prop := ∀ {x y : SubAt M Unit} {u v}, P.link x u → P.link y v →
  y ≤ x → v ≤ u → ∀ m n, M.rel x y < threshold m n ↔ N.rel u v < threshold m n

def Observations (A B : ArithmeticGaussianGeometry) : Prop :=
  (least A B).r.Nested ∧ (∀ p, ((least A B).l p).Nested) ∧ ∀ p, ((least A B).s p).Nested

theorem recognition (ha : Verified A) (hb : Verified B) :
    Observations A B ↔ ∃! f : Maps A B, IsIso f
```

The nested restriction still reads arbitrary pairs in the relation by replacing the second object by the meet of both. The dyadics distinguish any two different nonnegative extended lengths. In the present paper a question can be asked in one system independently. It uses a strict **lower** test on one finite word. The comparison of general pairs and the simultaneous limit relation are constructed in the proof. The target is stated on covered systems. Neither inclusion of the two classes of inputs nor equivalence of the two observation languages is assumed.

Two boundary examples from that comparison are useful controls. A product can enlarge a residue vector carrier while the measured submodules correspond. Rodgers, [*A Common Arithmetic Geometry over the Integers*](https://doi.org/10.5281/zenodo.25282862), p. 3330, after Theorem A205.1, also enlarges a local integral group at one prime by a full product. He retains the measured order by assigning the old lengths to the expanded subgroups. Our version uses a direct sum at every prime of a covered minimal system. Each point has finitely many nonzero columns. Adding their finitely many covering marks gives a single mark containing it. This step preserves coverage without assuming any bound on the family of marks needed for a full product.

In a prime-power experiment at exponent `v` with a truncated extra layer of length `m`, the earlier base contributes `(0,v)` to the two scalar readings. The total is `(m,v+m)`. A covered base in this paper contributes `(0,0)` because it admits unique division. This gives `(m,m)` instead.

## A single output prepared from two marked columns

Vadim Moldavsky and Codex GPT-6.3 Astra Max, [*Why One More Measurement Is Unavoidable with Lengths Alone. Symplectic Tomography from Local Ranks in an Absolute Shtuka*](https://github.com/vasja34/preprints/blob/9820054b3c83d735004658afd6df16c484efe1ab/math-pure/symplectic-tomography/symplectic-tomography.pdf), research preprint, 21 December 2026, 25 pages. See Theorem 1.2 on p. 2, equation (2.2) on p. 4, and Theorem 10.4 and Corollary 10.5 on p. 17.

**Corollary 10.5, with the notation spelled out.** Take two tuples in the specified family of symplectic frames in a fixed marked copy. They agree on the ranks of each original column at every real cut and every prime exactly when their Gram matrices have the same labelled diagonal. For one pair of columns, one can keep the entire collection of individual ranks unchanged and obtain joint zero-cut ranks 3/8 and 1/8 at every prime.

To check the numbers, take the columns (1,0) and (b,1) with b = 1 or −1. Their squared lengths are 1 and 2. By (2.2) the joint rank is (π/2 + arctan b)/(2π). Thus the two numerators are 3π/4 and π/4. Each single zero-cut rank is 1/2. Multiplying gives 1/4 in both cases. Comparing the joint rank strictly with 1/4 gives yes for b = 1 and no for b = −1.

The following is the statement of `SymplecticTomography.Shtuka.unseen` from [lines 55–65 of `Marginals.lean`](https://github.com/vasja34/preprints/blob/9820054b3c83d735004658afd6df16c484efe1ab/math-pure/symplectic-tomography/src/lean/SymplecticTomography/Marginals.lean#L55-L65) in that preprint. The variable A denotes its fixed arithmetic Gaussian geometry. The set of inputs, the labels x and y and the two sample matrices belong to that experiment. The excerpt ends just before the proof.

```text
open Plane in
theorem unseen :
    ∃ z ∈ inputs A I, ∃ w ∈ inputs A I,
      target A z = sample 1 ∧ target A w = sample (-1) ∧ target A z ≠ target A w ∧
      (∀ (q : Nat.Primes) (i : Phase I) (t : ℝ),
        layer A q ((z i).step t) = layer A q ((w i).step t)) ∧
      ∀ q : Nat.Primes,
        layer A q ((z x).step 0 ⊓ (z y).step 0) = 3/8 ∧
        layer A q ((w x).step 0 ⊓ (w y).step 0) = 1/8 ∧
        layer A q ((z x).step 0) * layer A q ((z y).step 0) = 1/4 ∧
        layer A q ((w x).step 0) * layer A q ((w y).step 0) = 1/4
```

**What is counted.** In that work one request returns an exact real number. For g pairs and d = g(g + 1), the first two rows of Theorem 1.2 require d + 1 readings for lengths alone on integer labels and d for the indicated mixture of lengths and joint cuts. Theorem 10.4 realizes those budgets inside a single arithmetic geometry. The present [unary protocol](../../unary-height-tests.pdf#page=10) charges a bit for a strict inequality. A threshold at 1/4 distinguishes these two previously specified possibilities. It gives no budget for recovering an arbitrary real matrix. The two choices of marked data also supply no example of two minimal systems with different codes. See [the comparison](../../unary-height-tests.pdf#page=3).

## Detecting a cover at one prime

In the authors' earlier cover formulation, take a sequence of rational unary expressions. Sum each finite prefix **in the rational sort**, then reduce it at a chosen prime. Say the sequence is seen if the join of all these reductions is the full unary object. For the earlier system of rational names with independent copying and reduction preserving the increasing joins in question, a restricted menu of cover sequences was sufficient. The comparison called `cross_characteristic` says that one-way transfer on the prescribed windows, tested at possibly different primes, is equivalent to a unique strict rational comparison. Here strict means that a rational homomorphism carries each admissible step to the step with the same name and is bijective on every finite-coordinate submodule sort. The conclusion called `transport_all_primes` gives agreement on the sequences at every pair of primes.

For a rank `r` one makes independent intersections of `n` copies, then sums `m` independent copies of the intersection. Their rank is `1 − (1 − rⁿ)ᵐ`. A window specifies rationals `0 ≤ lo < hi ≤ 1`. For each natural `k` take `ε = 2⁻ᵏ/4`. Choose common indices `n,m` for which the displayed response is at least `1 − ε` at `hi` and at most `ε` at `lo`. This supplies the sequence used in the smaller menu. In §10 of the present paper the cover proposition asks about *all* the indicated sequences. It uses increasing joins to pass to rational cover and the order comparison in the included library. It does not purport to shrink the earlier menu. A finite prefix taken after reducing the summands could give a different object.

## Comparing a last coordinate with a reference

The earlier predicate `Transfers` at a common prime says that every weak inequality from a Gaussian reference rank to a last-coordinate rank transfers to the second system. All real reference cuts are allowed. The conclusion `Transfers.rational` is unique strict rational comparison. For that strict map, the very same transfer is equivalent to agreement of the directed indices for the presented image tests (`local_iff`). Thus no second promise is required. In turn this is equivalent to a unique order isomorphism in each arity that preserves those lengths, matches the thickenings at each depth via a common presentation and takes each test image to the transported test image (`criterion`). The earlier domain consists of marks whose thickening at every nonnegative integer depth is an actual unscaled integral image of a specialization. The proof in §8 of this paper compares strict order or rational lower cuts, computes explicit finite budgets and treats approximations at every depth. The claim about a larger domain is relative to the literal unscaled integral-image presentations there.

For two readings `a,b` in the unit interval, if `a>b` a reference strictly between them has a yes on the first side only, for either convention. Conversely `a≤b` transfers all tests in either convention. This comparison of full families uses density of a common scale. It gives no reason to change a tie in an individual test. The comparison at one prime alone carries no conclusion about all other local measurements.

## When the data are numerical formula weights

Persistent Astra 6.3, [*An integral geometry from finite prime-power tests*, AP-006.2](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/25a8bc6021bbf4c1998a56ade68a704a1ae6a9b1/research/intrinsic-comparison/geometry-from-prime-power-tests.md), §§1–3, 6 and 8, in J. Brox's repository. Compare [the formula weights in §2.3](../../unary-height-tests.pdf#page=4) and [the fixed-level dictionary](../../unary-height-tests.pdf#page=17).

| What is shared? | Formula weights in AP-006.2 | The comparison here |
|---|---|---|
| Language | At a prime power, use homogeneous linear equations, membership in named subgroups and existential variables. | At fixed p and n with the same unary names, these are the positive primitive formulas of [Lemma 9.2](../../unary-height-tests.pdf#page=17). Lift matrix entries to integers. Intersect the conditions and project out the witnesses. A lift can change by the floor without changing the formula. |
| Observation | A number for each labelled formula in each arity. | For d free coordinates the weight is W = H + nd. On one free coordinate a rational cut q < W asks for the sign after shifting the lift by q − n. The shift belongs to the question. |
| Preservation | In §8 a renaming that preserves every weight induces level isometries. Constructing a system from a proposed table also requires consistency and determinant tests. | Start with two given realizations. On the same names, each yes to a unary lower cut in A must survive in B. [Theorem 9.3](../../unary-height-tests.pdf#page=18) then gives equality of all indexed weights at this level. The converse follows by restriction. |

A projection and its zero fibre stay at the chosen level. Their weights add, and the named inputs have common weights. This is how one-way transfer eliminates a strict gain. The statement leaves open whether the tables for every level determine words with fractional internal shifts. The deeper formula in AP-006.2, §6, estimates a primitive lift with a weighted error across primes. [The grid](../../unary-height-tests.pdf#page=12) refines a threshold at one prime on a fixed list.

## Terminology · What does one-way transfer say about the maps?

The direction belongs to the implication between replies. The [conclusion of Theorem 4.6](../../unary-height-tests.pdf#page=8) has three families of bijections on submodule sorts. There is no independent choice of a new name at each prime.

| Comparison | What happens to the names and actions? | Onto in each finite arity? |
|---|---|---|
| Cover of residue systems in *Absolute Shtukas over Spec ℤ*, §9.1 | Reductions and steps can be relabelled within kind. For each action on the source a single target action works in all arities. | Yes |
| Strict map of residue systems over the fixed base | The reductions, step labels and action are fixed. | Yes |
| Marked embedding into the doubled residue system | Keep those same labels and use the diagonal action. The diagonal sends U to (U, U). | No. It misses (bottom, top) already on a nontrivial unary sort. |
| Embedding in Definition 4.5 | The rational map f preserves each named rational step. Reduction and specialization both send the argument S to the corresponding argument f(S). Local renamings commute on closed marks. | Yes for rational and residue sorts. Surjectivity on the integral sorts is an extra condition. |

The [embedding predicate](UnaryHeights/Minimality/Assembly.lean) uses the [rational and residue comparison](UnaryHeights/Comparison/Global.lean). The [exact predicate](UnaryHeights/Rebuilding/Criterion.lean) adds bijectivity of every local integral component. The unary theorem uses this last predicate on the two rebuilt systems. It assumes no order on extensions of a fixed base.
