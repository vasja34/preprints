# The Cost of One More Threshold

**Website** <https://vasja34.github.io/preprints/math-pure/flag-resolution/>

Open [the Reader Lab](../dashboard.html) directly in a browser. It runs without a server. The [companion](../flag-resolution-companion.pdf) develops the first exercise with pencil and paper. All initial answers, diagrams and calculation tables are also present when scripting is disabled. The first drawing is shared with the [article guide](../README.md).

## How to use it

Try a change, commit the field with Tab and follow a section link. Browser Back and Forward revisit committed states. Reset affects that section. **Reset all experiments** at the end restores every input. Joint counts use the ticket fraction from the preceding section. Resetting only the cuts leaves that fraction in force. A missing or invalid entry clears the affected calculation. For numeric fields use ordinary whole numbers without exponent notation.

| Section | Input and challenge | What the result means |
|---|---|---|
| First mark | Start with one, two or three marks. Predict the least size. | Crosses show a violated constraint. Doubling all counts and sizes preserves the fractions. |
| Tickets | Numerator 0 to 1,000, denominator 1 to 1,000. Try 1/10. | Weights 1/5, 1/5 and 3/5 give a minimum of 3/5. A first average above 1/8 contradicts the next reading. |
| Joint counts | Three integer cuts from −3 to 3 in order C, A, B. Compare the two checks. | Strictly smaller scores are lost. Sum the weighted shares before comparing to the target. |
| Grid tail | N from 1 to 10, spacing 1 or 1/2 and tolerance 0 to 10,000 millionths. | Each displayed addition gives a triple. The full test also uses singles and pairs. The stated interval encloses the infimum at those tolerances. Zero at the lower end can be inconclusive. |
| Three cuts | Spacing 1 or 1/2, step 0 to 10. Move to the regular endpoint. | Every row outside the four regular types changes one mixed triple. The exceptional frequency falls to zero at step 10. |
| Shared cuts | 3, 6, 9 or 12 cells with integer positions −48 to 48 in quarters of a cell. | The same phase controls both copies of a repeated cut. The comparison changes radius to keep the cell width fixed. |
| Size cap | Integer D from 6 to 1,000,000. Compare 6,000 and 600,000. | The better guarantee changes. The pointwise comparison between the actual two worst errors is only claimed for all sufficiently large caps. |
| Placement | 2 to 32 intervals and 0 to 80 percent transferred. | Bars represent shares of the area, with the largest bar rescaled to the available height. Dashed line at the equal share. Compare [Figure 3](../flag-resolution.pdf#page=20). |

The first three sections use the finite exercise profile. The next two concern Gaussian data. The shared cuts panel conditions on the radius and calculates exact fractions. The size cap averages over radii. The placement experiment uses the separate list of 6n observations. These objectives use different units.

## Numerical scope

The grid bounds are rounded outwards using [tabulated enclosures](tables.js). The three-cut and cap tables round to six decimal places. For placement write x = w² and integrate a multiple of w² exp(−w⁴/4) on 0 to 3 by composite Simpson quadrature with 512 panels. The common normalization cancels. Invert with 38 bisections. The final displayed term uses the Gaussian tail at the last finite threshold. The integration cutoff, quadrature and display rounding make this an illustration. See the [independent comparisons](../tests/README.md) for tested tolerances. Only the paper proves the limits.

## Rebuild

From the article directory run `python3 -IB visualizations/dashboard.py`. It compares [the template](reader.html.in), [styles](reader.css), [initial data](tables.js), [calculations](reader.js) and the shared [navigation style](navigation.css) and [behavior](navigation.js) with the page, including the content policy hashes. With `--write` it rebuilds the page in place. Use that option only on a working copy. The template already contains the static initial answers. After changing the mathematics, update those answers and the [opening drawing](opening.svg) together.

For the offline browser tests and numerical controls run `bash src/verify_results.sh --quick`. It skips proof compilation and replay. The [test guide](../tests/README.md) gives the full procedure.
