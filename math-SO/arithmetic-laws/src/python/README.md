# Start with the child list

**Website** <https://vasja34.github.io/preprints/math-SO/arithmetic-laws/>

Run the examples from the [article folder](../../README.md) with Python 3.12. These commands need only the standard library. Start from a nonempty, mutually reachable binary sheet. Give one case-sensitive letter per name, exactly one child pair for every name, and nonempty piles for e and w. The order of the rules fixes the order of the columns.

```bash
python3 -IB src/python/from_sheet.py a=ao,b=bo,c=co,o=af,f=bc c acc square 3
python3 -IB src/python/from_sheet.py a=ao,b=bo,c=co,o=af,f=bc c acc fill ababab acc
```

[The program](from_sheet.py) takes the rules, e, w, an operation and its arguments. It searches the graph, records both sides of the diagonalization over the integers and derives the coordinates. It checks the section and a witness for every discarded relation. It computes the stationary image, the row bound on heights and a positive doubling column. Both examples return level 3, cell [0, −3], offset 5 and the same five positive columns. Read the output matrices by rows.

| Request after e and w | Meaning |
| --- | --- |
| `square D` | For D positive, require the square of the action to give D reversed copies. |
| `choose T N` | Ask for trace T and determinant N. At positive level try residues in increasing order. At level zero use the smaller integer root. |
| `fill Z X` | Set the square of w to the class of the pile Z. Realize multiplication by the pile X. |
| `lift A B C D` | Implement the prescribed matrix with rows (A,B) and (C,D). |
| `inspect A B C D` | Lift it, then look for all minimum-index starts if the discriminant is negative. |

The output includes `P` for opening, `q` for the two coordinates, `m` for the level, `U` and `V` for stationary columns, `h` for the doubling column, `signed` for the original list, `offset` for the correction and `M` for the completed list. The field `at_e` is the absolute tile area at e. When positive it gives the index. A zero area means the image has infinite index. Try `inspect 0 0 0 0` on the five names to see this boundary. A zero level admits just height zero in the mark. A negative discriminant means 4N − T² is positive. Outside this last hypothesis the lift still makes sense.

For a controlled failure change the final 3 to 1 in the first command. The message is `impossible: No admissible action` with exit 1. Exit 2 denotes an input outside the contract. This interface admits 52 names. Enumeration of residues or rectangles can be large. The [browser version](../../dashboard.html#move) has smaller limits.

## Independent calculations at known levels

[The reference driver](reference.py) prints a named table or a single request. Supply a table stem from the [table guide](../README.md), without its suffix. The level-based commands and their input ranges coincide with the [Rust interface](../rust/README.md). They use a chain with m + 6 names. At m = 3 that chain and the five-name example have the same mark in the plane but different raw rules.

```bash
python3 -IB src/python/reference.py --choose 5 0 1
python3 -IB src/python/reference.py --inspect 3 1 -2 3 -1
python3 -IB src/python/reference.py --cost 8 0 15 3
```

These give eleven columns for the quarter turn, a minimum of two for a form of content one, and a withheld-residue price of five. [Sheet calculations](sheets.py) check the two orders of operation by summing incoming columns. [Uniform arities](arity.py) eliminate the chain names. [Readings](readings.py) compare the full search rectangle, square counts and modular tests. [Pricing](pricing.py) searches decision trees by partitioning the remaining alternatives for the small comparison. A single cost request reports the lists without doing the exhaustive tree optimization.

Use the [verification driver](../../tests/README.md) to regenerate and compare all the tables in a new directory.
