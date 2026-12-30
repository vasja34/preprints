# Reading the formal statements

**Website** <https://vasja34.github.io/preprints/math-SO/arithmetic-laws/>

The [formal section](../../arithmetic-laws.pdf#page=21) uses the namespace `SplitArithmetic`. The [proof index](results.csv) gives the printed number, page, purpose, declaration, kind, path relative to the reader root, source line and target audit. It covers 960 named declarations, including 656 theorems, 283 definitions and 21 inductive or structure entries. These counts describe the indexed names. Generated projection and recursion declarations need separate inspection.

| Import root | Project modules in the closure | Newly indexed names | Theorems among those names |
| --- | ---: | ---: | ---: |
| [SplitArithmetic](SplitArithmetic.lean) | 50 | 568 | 378 |
| [SplitArithmetic.All](SplitArithmetic/All.lean) | 105 | 392 | 278 |

The full import includes the core. Both include their root module. The second audit addresses the additional names and independently traverses the full closure. Adding 50 to 105 would count the core twice.

## Follow a proof

1. [Trades](SplitArithmetic/Trades.lean) compares multiplicity columns under reversible splits. An empty context is permitted. The comparison that gives a group of classes concerns nonempty piles. This is the local formal bridge for Proposition A.9 of the preceding article.
2. [Charts](SplitArithmetic/Charts.lean) requires the coordinates to identify the full quotient. Read `tray_test` with both its trade comparison and the literal equality. [Actions](SplitArithmetic/Actions.lean) requires one substitution per action that works for every nonempty input. [Cyclic quotients](SplitArithmetic/Cyclic.lean) give the broader supply theorem.
3. [The last entry](SplitArithmetic/Corner.lean) distinguishes unique existence for an input pile from a description of every law. Use `law_description` for exclusion, `answer_on_bags` for the unique-existence test and `forced_laws` for symmetry and associativity. Representatives of a law may vary. [The actual five columns](SplitArithmetic/Witness.lean) and the [least correction](SplitArithmetic/Least.lean) check different claims.
4. [Construction](SplitArithmetic/Construct.lean) chooses a suitable action. [Individual starts](SplitArithmetic/Oriented.lean) and [the rectangle](SplitArithmetic/Rectangle.lean) inspect a given action. The latter search has a sign hypothesis. [The image index](SplitArithmetic/Index.lean) counts additive cosets.
5. [Recognition](SplitArithmetic/Equivalence.lean) fixes the unit. [Decoding](SplitArithmetic/Decoder.lean) assumes truthful replies and a bound. [No bound](SplitArithmetic/NoCap.lean), [known residue](SplitArithmetic/Decision.lean) and [withheld residue](SplitArithmetic/Withheld.lean) use different promises. The exact cost is for deciding generation at e.
6. [Recovery with a supplied residue](SplitArithmetic/Short.lean) uses the same questions. The returned pair can use the entire transcript. At a bound of three the price is optimal even for this stronger task. At four the list can fail. The explicit statements are `short_price`, `four_questions` and `next_bound`.
7. The larger import also includes [the rank bound](SplitArithmetic/WeightRank.lean), [simultaneous realization](SplitArithmetic/Realization.lean), [rational actions](SplitArithmetic/RationalTest.lean), [a counterexample to sufficiency of preservation](SplitArithmetic/SquareActions.lean) and [finite observations](SplitArithmetic/Survey.lean). Read the [full list](results.csv) for the lemmas connecting these statements.

## Recheck the library

Use the [test guide](../../tests/README.md). The source tree contains no compiled objects. The project pins [Lean](lean-toolchain), [Mathlib](lakefile.toml) and all direct and transitive [package revisions](lake-manifest.json). Use `bash src/verify_results.sh --lean --offline` from the reader root after preparing the checkouts. The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit checks types and bodies, including dependencies through generated declarations.

The printed construction, the browser and the control programs are not compiled by Lean. Existence of a commuting lift alone does not certify that any particular program returned the least correction. Compare the arithmetic against the [finite controls](../README.md), and compare each theorem against its actual statement and assumptions.
