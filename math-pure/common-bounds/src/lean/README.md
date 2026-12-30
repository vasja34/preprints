# What the formal statements test

**Website** <https://vasja34.github.io/preprints/math-pure/common-bounds/>

Start with the [index](results.csv). Each row links a printed result to a declaration, its role and its source line. Definitions, intermediate claims and complete assertions have different roles. The two audit roots are [CommonBounds](CommonBounds.lean) for the mathematics and [CommonBounds.All](CommonBounds/All.lean) for that material plus the [companion exercises](CommonBounds/Reader.lean).

### Which law is forced

* [Ceiling](CommonBounds/Ceiling.lean) compares the least law with every separately concave covering function. [Failure](CommonBounds/Failure.lean) uses copula competitors in the obstruction. These two quantifiers matter when no least law exists.
* [Global](CommonBounds/Global.lean) proves the shape of the quadratic solution and its values at a sixteenth and a half. [Least](CommonBounds/Least.lean) supplies the comparison. [Aliases](CommonBounds/Aliases.lean) proves `identifies_iff` for all pairs of unit cuts, and `independent_covers` outside the identifying set. The class being identified consists of covering copulas. Even complete knowledge of the least cover does not identify a lost input.
* [Observation](CommonBounds/Observation.lean) controls the worst excess over all covers and evaluation points for one fixed test. The constants may depend on that test. The sharp examples have to agree at both joins.

### Which condition raises a bound

[OneCap](CommonBounds/OneCap.lean) verifies the one-point upper bound and gives a sufficient condition for a minimum of two laws to be a copula. [PriceChain](CommonBounds/PriceChain.lean) uses a list of pairs (cut, proposed entry). Each adjacent mixed supremum is tested against **every** real upper bound. Different members may force the two values. `Price.chain_iff` gives necessity and a covering law that realizes the whole vector simultaneously. [TwoPrices](CommonBounds/TwoPrices.lean) specializes to two quadratic cuts. The sum of the increases and their maximum are different objectives.

[ThreePrices](CommonBounds/ThreePrices.lean) uses `IsLeast` in each of the three classes at one designated cut. Existence is part of each statement. The first coordinate is the one with concave sections in the middle case. Transposing a cover gives the other orientation. The proof works with cumulative functions and rectangle inequalities. The companion's interval exchanges are a visual interpretation. A separate discrete computation checks their prefix counts.

### Which data are known

* [ContactSet](CommonBounds/ContactSet.lean) recovers the ceiling from the shortest contact interval. [Inversion](CommonBounds/Inversion.lean) allows both orders of a pair in its modulus. [Reconstruct](CommonBounds/Reconstruct.lean) proves the optimal worst-case radius by attainment. [EndpointSearch](CommonBounds/EndpointSearch.lean) instead counts two queries per step **per requested cut**. A finite collection of midpoint answers need not be convex.
* [Recovery](CommonBounds/Recovery.lean) bounds the forward error of the two-batch rule. The counts concern queries to the ceiling. The computation between queries is a separate cost.
* [Uniform](CommonBounds/Uniform.lean) takes a supremum over the whole family before passing to small cuts. [Strip](CommonBounds/Strip.lean) gives an exact local solution with a positive cutoff. [Moving](CommonBounds/Moving.lean) permits paths subject to the stated scale assumption. [Attainable](CommonBounds/Attainable.lean) allows the interval left unchanged to depend on the requested coefficient.

### How to audit

Run `bash src/verify_results.sh --lean` from the article root. [Instructions and logs](../../tests/README.md) cover the pinned Mathlib checkout, negative controls, axiom reports and fresh replays of both roots. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. No browser behavior, numerical display, bibliography or interpretation of the names of the ranks is encoded in these propositions.
