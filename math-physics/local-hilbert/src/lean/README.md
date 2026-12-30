# Formal statements

**Website** <https://vasja34.github.io/preprints/math-physics/local-hilbert/>

Open [results.csv](results.csv) for 461 printed addresses, one per distinct indexed declaration. The core has 304 theorems among 448 entries. The additional reader layer has 12 theorems among 13 entries. Definitions, instances and inductive declarations have their own roles. The numerical construction relies on substantive imported mathematics.

## Start from the conclusion

1. [Witness](LocalHilbert/Witness.lean) specializes the arithmetic laws, image ranks and metric to `AbsoluteShtuka.witness`. [Cuts](LocalHilbert/Cuts.lean) intersects rational submodules before applying one local reading. [Sites](LocalHilbert/Sites.lean) requires support and actual independence. [Sphere](LocalHilbert/Sphere.lean) places all orders at one radius and gives centred flats.
2. [Local](LocalHilbert/Local.lean) distinguishes a sphere from nonempty open subsets. Its `most` statement counts bases for each prescribed shift. [Tail](LocalHilbert/Tail.lean), [Matching](LocalHilbert/Matching.lean), [Projectors](LocalHilbert/Projectors.lean) and [Walsh](LocalHilbert/Walsh.lean) give the quantitative steps. [Sharp](LocalHilbert/Sharp.lean) allows a different extremizer for each chosen direction.
3. [Subspace](LocalHilbert/Subspace.lean), [Bundles](LocalHilbert/Bundles.lean) and [Reciprocal](LocalHilbert/Reciprocal.lean) separate the family estimate from the sufficient equality condition. [SmallTest](LocalHilbert/SmallTest.lean) reduces the finite certificate in the kernel. [Strict](LocalHilbert/Strict.lean) and [Boundary](LocalHilbert/Boundary.lean) lift it to arbitrary Hilbert recordings and the exact minimum.
4. [FourOptima](LocalHilbert/FourOptima.lean) and [FourPlane](LocalHilbert/FourPlane.lean) separate the best average from the best guarantee for a specific family in dimension four. [FourTables](LocalHilbert/FourTables.lean) checks the compressed integer table against its defining sums. [FourDecode](LocalHilbert/FourDecode.lean) lifts all 65,536 cases to arbitrary matrices. [FourControl](LocalHilbert/FourControl.lean) shows why testing only rank-one characters fails.
5. [Shear](LocalHilbert/Shear.lean) realizes a genuine failure of the residual-only test. The normal product in [Splitting](LocalHilbert/Splitting.lean) lives in the ambient cone. [States](LocalHilbert/States.lean) uses finite complex matrices and trace distance with its factor one half.

## Two import roots

[LocalHilbert](LocalHilbert.lean) has 1,129 project modules in its closure. [LocalHilbert.All](LocalHilbert/All.lean) also imports [the elementary calculations](LocalHilbert/Examples.lean), bringing the total to 1,131. The two roots overlap. They share 1,070 foundation modules, 13 absolute-shtuka modules and two signed-axis modules. The project includes the [foundation notice](Foundations/NOTICE), [licence](Foundations/LICENSE), [upstream file record](Foundations/upstream.tsv) and [source inventory](../../tests/lean/sources.tsv). The signed-axis files expose the marking in this project. Imported work retains its original attribution. The [paper](../../local-hilbert.pdf#page=2) distinguishes prior results from additions.

Run `bash src/verify_results.sh --lean` at the article root. See [instructions](../../tests/README.md) for the combined and offline modes. The driver inspects declarations against actual definitions, rejects changes to source, imports, assumptions and test statements, and requests a fresh replay of each root with `leanchecker --fresh`. Six altered conclusions change a matching multiplier, projection count, threshold, family value, vote count and signed reply. The controls require an accepted positive example and specific rejections. A normal Lake build alone does not run these checks.

Each report lists the allowed foundations `propext`, `Classical.choice` and `Quot.sound` and compares the declarations with that set. Rejection of an altered statement tests the supplied argument. It does not constitute a proof of the negation. The [paper's verification section](../../local-hilbert.pdf#page=17) explains the scope.
