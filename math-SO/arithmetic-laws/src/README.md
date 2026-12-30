# A guide to the calculations

**Website** <https://vasja34.github.io/preprints/math-SO/arithmetic-laws/>

For the first example use the five printed trades as input to [the Python procedure](python/from_sheet.py). For a second calculation, [the Rust program](rust/README.md) and [the Python reference](python/README.md) can each produce the following tables. For a proof, follow the [statement index](lean/results.csv) using the [Lean guide](lean/README.md). See the [computational section](../arithmetic-laws.pdf#page=19) for the precise assertions.

## Read the tables

Each file has a header in addition to the entries below. Integers are exact. In a field with several integers the separator is a space. The first position in a program array or a CSV child list is zero. Matrix rows are output coordinates, columns are inputs. The ordered pair of class coordinates gives steps right and up.

| Table | Entries | What one entry measures |
| --- | ---: | --- |
| [five](data/five.csv) | 5 | One input letter in a,b,c,o,f order. Read the signed and repaired columns vertically. |
| [laws](data/laws.csv) | 4,225 | A proposal w² = pw + qe at a given level. A blank entry after rejection is inapplicable. |
| [lifts](data/lifts.csv) | 343 | One matrix entry of a seven-name lift. The operators are J, S, N and the four matrix units. For the same w in the [product table](../arithmetic-laws.pdf#page=11) use J, −S, −N. |
| [levels](data/levels.csv) | 97 | One compressed presentation with its least and greatest tested entries. |
| [tables](data/tables.csv) | 1,256 | A name, its children and its coordinates in one of those presentations. |
| [rules](data/rules.csv) | 15,360 | A child list for one parent of a uniform-arity presentation. |
| [marked](data/marked.csv) | 48 | One of the presentations, with the torsion and stationary data checked by elimination. |
| [spectrum](data/spectrum.csv) | 6,272 | One trace and determinant request. Inspect the chosen representative only after a successful test. |
| [indices](data/indices.csv) | 2,619 | One successful request. The first field counts lines in the spectrum file, including the header. The two representatives solve different evaluation problems. |
| [grid](data/grid.csv) | 2,800 | A nonzero start on a board. Here k means the board parameter M, tx and ty give the moved arrow, and west tests the target (−1, 0). |
| [decisions](data/decisions.csv) | 1,662 | One possible residue. Each pair in the last field gives scale then shift. The withheld price is shared by all rows with the same public data. |
| [squares](data/squares.csv) | 768 | One discriminant and radius. Compare the first excess, the total in an aligned square and the recovered row bound. |
| [inclusion](data/inclusion.csv) | 2,304 | An ordered pair of positive levels and a separating test when required. |
| [commutators](data/commutators.csv) | 833 | An exact commutator-square question. |
| [collisions](data/collisions.csv) | 48 | An agreement at finite precision between level zero and a positive rival. |

## Counting the spare piles

In [indices.csv](data/indices.csv), use the compressed rules from [tables.csv](data/tables.csv). Begin with the six original names and use a doubling when a required height is even. At an odd height above one add a single unit to the preceding height. If N names occur, start the first six counts of the neutral pile at 2^N. Traverse the added names in reverse order. Each receives half its incoming multiplicity, counting a repeated child twice. Read the last four fields as the correction and least final entry, first for the recorded action and then for the chosen action.

The command `--choose` uses a chain of m additions and a primitive doubling column. For spectrum line 132, the chosen action gives (1, 64) in the table and (2, 2) with `--choose 1 1 2`. At line 643 compare (1, 126) with (3, 1). The number of piles required can change when we change what one pile contains. The induced matrix stays the same. Compare [the two sheet constructors](python/sheets.py) with [the independent Rust implementation](rust/src/boards.rs).

## Why compare two programs?

In the most sensitive comparisons the methods differ. For example the Python calculation visits a rectangle of all possible minimizers. Rust reduces a quadratic form by changes of variables. For small public promises Python optimizes over subsets of possible reply patterns. Rust constructs the prime lists and executes the observer on hidden actions, including changed coordinates. The [test suite](../tests/README.md) compares the emitted files byte for byte against the tables and each other. A match addresses these finite domains. It does not certify a program on every input.

These controls use the authors’ splitting and observation calculations, including the earlier arithmetic, realization and finite-observation examples. The [references](../arithmetic-laws.pdf#page=27) identify prior mathematical sources. The proof project links [Lean](https://github.com/leanprover/lean4/tree/v4.37.1) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) from the reader's installation. Their source trees and dependency licences remain upstream.
