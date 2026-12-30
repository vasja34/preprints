# What the experiments measure

**Website** <https://vasja34.github.io/preprints/math-pure/symplectic-tomography/>

Open [dashboard.html](../dashboard.html) from the extracted directory. An internet connection is unnecessary. The first scene asks for a prediction. Change one input at a time. Use the fixed list on the right for navigation. On a narrow screen, Labels reveals the names. Tab moves between controls. Enter or Space selects a button. Arrow keys change the focused slider. Browser Back and Forward restore earlier choices. Reset all restores the initial values. The printable layout includes questions to try by hand.

The first letters x and y name paired arrows. A walk tells how many times to use each arrow. Energy is its squared length. A shared arc is the probability that both arrows have nonnegative dot product with the same isotropic Gaussian direction. In a plane it is measured in turns. A shadow in the unit-axis example is a signed cosine.

| Scene | Read this quantity | Formal justification |
|---|---|---|
| [Two tips](../dashboard.html#plane) | The blue and plum semicircles show where the dot products are nonnegative. The green part of the rim is their angular intersection. The right and left fractions are exactly 3/8 and 1/8. Boxes A through H begin at the bottom. For these two leans each sign stays constant inside a box. | [Plane](../src/lean/SymplecticTomography/Plane.lean) |
| [Count](../dashboard.html#budget) | [budgets.csv](budgets.csv) gives pairs, four worst-case counts, then lower and upper bounds on the optimum for a fixed energy list. The third count recovers the scale class only. | [Budgets](../src/lean/SymplecticTomography.lean) and [fixed lists](../src/lean/SymplecticTomography/FixedDesigns.lean) |
| [Tie](../dashboard.html#tie) | In [ties.csv](ties.csv) the first two entries are step counts. Divide the next two by two to get the horizontal leans b. The last column is the common squared length. The third walk uses the same two tips. A second walk with no plum leaves infinitely many tips. | [Parabola](../src/lean/SymplecticTomography/Parabola.lean) |
| [Two sheets](../dashboard.html#sheets) | The blue and plum partner arrows have one projection on each sheet. The first area is −1. The second is the trial step. Only +1 gives a legal table. The two independent leans persist in the next experiments. | [Oriented areas](../src/lean/SymplecticTomography/Examples.lean) |
| [Four tables](../dashboard.html#four) | [four.csv](four.csv) starts with signed steps s,u. Read six squared lengths, the results for one and two copies of the last partner, then the partner dot product. The forks are schematic. Only the labels carry values. | [Walks](../src/lean/SymplecticTomography/Walks.lean) |
| [Column recovery](../dashboard.html#decode) | The six mixed answers refer to the same hidden table selected above. The two first lengths and their angle are held fixed. Each column starts with signed shadows and ends with restored horizontal steps. | [Worked example](../src/lean/SymplecticTomography/Four.lean) and [Schur complement](../src/lean/SymplecticTomography/Schur.lean) |
| [Sealed walks](../dashboard.html#challenge) | Eight messages use the eight rows of [four.csv](four.csv). The first two have the same unsigned shadows. A correct answer fills entries of the Gram matrix. Inspecting a solution loads it into the two earlier walk and column experiments. | [Six readings, predicted endpoints and energies](../src/lean/SymplecticTomography/Practice.lean) |
| [Disk](../dashboard.html#disk) | The first two entries of [disk.csv](disk.csv) are in fifths and the last in twenty-fifths. Only positive remainders r/25 work. The squared length is 25/r. In the hemisphere view the vertical component of the unit arrow is √r/5. Rotation changes only the projection. | [Open disk](../src/lean/SymplecticTomography/Lab.lean) |
| [Tilt](../dashboard.html#tilt) | Keep the same grid point and a first partner score of 1/√3. In the top view a point must project to both chosen shadows. In the second view its score pair must be strictly inside the rim. Tilting the axes changes the rim in the score plot. It can also move the point in the top view. Try zero for both scores and see which features stay put. | [Perpendicular and oblique coordinates](../src/lean/SymplecticTomography/Tilt.lean) |
| [One table, two routes](../dashboard.html#workbench) | Each run starts afresh. The length route reads six squares and, after separation, a seventh. The rank route reads two positive cuts and four joint cuts. The 45° comparison uses a diagonal of length √2. | [Energy protocol](../src/lean/SymplecticTomography/EnergyUpper.lean), [mixed inverse](../src/lean/SymplecticTomography/Mixed.lean) and [column splitting](../src/lean/SymplecticTomography/Schur.lean) |
| [Ruler](../dashboard.html#ruler) | Blue and plum lengths are rescaled reciprocally. The sum slope is exact. The displayed shared fraction uses the arctangent formula and is rounded to six decimal places. | [Stretch and sum](../src/lean/SymplecticTomography/Lab.lean) |
| [Units](../dashboard.html#fixed) | In [units.csv](units.csv) the two upper bounds are exact millionth multiples after outward rounding. Horizontal positions are logarithmic approximations. Circle and square refer to the same rays at two scales. | [Certificates](../src/lean/SymplecticTomography/Checked.lean) |
| [Near the edge](../dashboard.html#limits) | The two probabilities and their difference are separately rounded to eight decimals. The exact gap 2b+1 belongs to the squared lengths. | [Instability](../src/lean/SymplecticTomography/Plane.lean) and [rounding](../src/lean/SymplecticTomography/Consequences.lean) |
| [One rank in the shtuka](../dashboard.html#shtuka) | Move the height, switch the lean and try another prime. The two curves stay fixed. At zero, predict the overlap before comparing the boxes with the same letter. Read the local index of the resulting intersection. | [Exact profiles](../src/lean/SymplecticTomography/IndividualRanks.lean), [same marginals](../src/lean/SymplecticTomography/Marginals.lean) and [one local index](../src/lean/SymplecticTomography/FiltrationRanks.lean) |

The [row exercise](../dashboard.html#fixed) uses seven seeds from [the list of directions](../tests/data/designs.json). Compare their two successive transforms with rows 8–14 and 15–21. A finite comparison checks the expansion. The injectivity certificate takes the complete list as input.

The [fresh cards](../dashboard.html#sealed) turn two ranks into a prediction. The control card uses perpendicular arrows of length one. The two tilted cards share individual lengths 1 and √2. No button for these cards consults the setting of the earlier drawing.

## Why the last experiment works

The first two plots are the individual records already given to you. They use standard deviations 1 and √2. For each column the value at height t is the probability that a centred normal variable of that size reaches t. The blue and plum curves differ from one another. Each curve agrees with its own copy for the opposite lean, even beyond the plotted interval. The plot samples from −3 to 3. The proof covers every real height.

The boxes represent equal sectors of direction in the Gaussian model. The experiment uses the same direction for both slips. A shared letter therefore means that both tests pass together. This trick counts the exact mass because the boundary rays here lie on sector edges. A general pair of arrows would cut some sectors. The letters do not stand for elements of a residue field.

In the shtuka, prepare the two named filtrations from the same hidden tuple. Form the intersection U of their zero cuts in the rational space. At the selected prime p, read the first relative index of the realization of U. The count shows the cost of this one joint query in the current example. The individual records are supplied as a challenge. They do not give a free way to measure lengths in the recovery problem. Changing the prime repeats the experiment on the same U. Changing the lean changes the tuple.

The last panel links to the two PDFs and the proof guide. All drawing coordinates are for display. The length formulas and exact tables determine the answers. The hemisphere uses orthographic projection. Its apparent distances depend on the view. No value is inferred from pixel measurements.

## Local checks

```bash
python3 -IB src/python/observations.py
python3 -IB visualizations/dashboard.py
```

By default these commands only compare. On a working copy, `--write` on the first replaces the CSVs and [tables.js](tables.js). The same option on [dashboard.py](dashboard.py) then embeds these tables, the [template](reader.html.in), [style](reader.css), [control code](reader.js) and the navigation [layout](navigation.css) and [logic](navigation.js) with matching content hashes. Figures in the template give a static reading when scripting is disabled. The [browser tests](../tests/test_dashboard.py) check both readings against the underlying formulas.

## Bring six readings

At [the workbench](../dashboard.html#workbench) the sealed tables A and B share the first six energies. The separate form below them accepts new data. Set a prediction, trace the branches, then use Back or Reset example. Order and limits are printed beside the input. Whole numbers from 1 through 50 keep the integer numerators exact. A negative square rules out a branch. An irrational first root stops this calculator without deciding existence. A final radical can be displayed symbolically. For the examples and independent mixed calculation see [the two setters](../symplectic-tomography.pdf#page=25) and [the executable check](../src/python/reconstruction.py).
