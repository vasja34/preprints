# Independent finite checks

**Website** <https://vasja34.github.io/preprints/math-SO/rules-of-observation/>

Use the standard library for a single instance. From the reader folder run

```bash
python3 -IB src/python/reference.py --plan 2 2 4 2
python3 -IB src/python/reference.py --plan 2 2 7 4
```

At two markers the ordinary lists are both 1 + 1. The first design isolates points. The second can recognize a ray. Its residual list is one block of size one and its slot charge is 8 + 2 = 10. For the search order see the [construction](../../rules-of-observation.pdf#page=16). The [separate calculation](../../rules-of-observation.pdf#page=25) explains the reserved branch.

## How to read the output

The single-plan command takes `m c k t` in that order. It has the same bounds as the [native command](../rust/README.md). In [plans.csv](../data/plans.csv) the first four columns specify that input. The first successful tree is printed with parentheses and plus signs. The ordinary and residual lists minimize slot cost at the stated width. A dash in a list means there is no such width allocation, with zero as the missing charge. A positive charge exceeding the slot budget still prints, even when the corresponding tree is absent. The final field records the whole-level class for AB with unrestricted additions.

* `constants` permits only the empty and full sets.
* `points` permits finite sets of excesses and their complements.
* `intervals` permits finite unions of integer intervals, including rays.

[planning.py](planning.py) enumerates unordered partitions and stores the cost frontier. To rebuild the first tree it tries the minimum possible left width at each marker split. Larger left allocations cannot save the right child. The native search scans the width pairs directly. The slot-optimal and first successful constructions need not use the same blocks.

## What the rows count

| Table | Rows | Comparison |
| --- | ---: | --- |
| [capacity](../data/capacity.csv) | 3,520 | Counts of each permitted block size against a bound obtained by trying all width splits. |
| [signed](../data/signed.csv) | 140 | Each row covers 441 side counts. The two cost columns are separate minima. Test them jointly before using them. |
| [stages](../data/stages.csv) | 156 | Join actual children, then refine by translations, compared with the direct list of factors. |
| [probe](../data/probe.csv) | 3,960 | For each ordered device try every Boolean colouring of its distinct endpoints, then compare with the feedback rule. |
| [menus](../data/menus.csv) | 64 | Project replies onto each subset of handles and look for a shared transcript with opposite verdicts. |
| [plans](../data/plans.csv) | 35,840 | First tree, least slot costs before and after a fixed reservation, and the resulting class of answers. |
| [ground](../data/ground.csv) | 16 | Assign a bit independently to each of four structural classes. |
| [turns](../data/turns.csv) | 330 | Unordered pairs of distinct zero-marked starts for each nonempty selection of offsets. |
| [bags](../data/bags.csv) | 600 | Three menus, two levels and 100 ordered pairs of short side words. Empty cells in the word columns denote empty words. |

[readings.py](readings.py) uses integer positions and truth tables to check the word calculations. [reference.py](reference.py) writes both output streams under `controls/` in the fresh run directory and compares their bytes with the distributed CSV files. See [the test guide](../../tests/README.md). These comparisons cover the listed inputs. The proofs of the general results use the mathematical arguments and indexed Lean declarations.
