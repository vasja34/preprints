# Reading the checked claims

**Website** <https://vasja34.github.io/preprints/math-SO/hidden-laws/>

[Start with the index](results.csv). Its addresses point to the [research PDF](../../hidden-laws.pdf#page=20) and to the first line of each declaration. Run `bash src/verify_results.sh --lean --offline` at the article root with the [pinned environment](../../tests/README.md). The proof sources import Mathlib under the toolchain and revisions recorded here.

- [Observer](Hidden/Observer.lean) uses a set of maps closed under pointwise addition and negation, zero, identity and composition. Its result applies also without the assumption that each map is additive. A stable subgroup contains the simultaneous image of each member. The matching map may change between tuples.
- [Plane](Hidden/Plane.lean) uses four integers in row order. The two equations defining `allowed` select the four-element field modulo two. `substitute` matches every integral input separately. `negative` excludes a square equal to minus the identity for that ring. `positive` exhibits the unrestricted turn.
- [Lift](Hidden/Lift.lean) takes explicit matrix identities as hypotheses. In `transfer` the quotient map still appears on the right. Surjectivity is needed to conclude evenness on the quotient. The seven-type identities are checked in print and in Python. In `signed_lift` the integral matrix with the required double is supplied.
- [Example](Hidden/Example.lean) checks that Keep and Erase cannot be paired in the specified way. Its three-cycle calculation returns integer coordinates before reduction.

The main closure imports Observer, Plane and Lift. The reader closure adds Example. Each is replayed independently. The second includes the first. The index counts distinct declarations once. The scope excludes positivity, concrete graph realization, the general classification and its consequences, the orbit census, computational implementation and the signed-product theorems.
