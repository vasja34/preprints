# A finite search in coordinates

**Website** <https://vasja34.github.io/preprints/math-pure/symplectic-tomography/>

Run `python3 -IB src/rust/controls/finite/reproduce.py` from the article directory. The [driver](finite/reproduce.py) uses Python 3.12 and Cargo offline. It checks [four.csv](../../../visualizations/four.csv) and [ties.csv](../../../visualizations/ties.csv) byte for byte and tests invalid arguments. The search uses the Rust standard library and keeps its assertions active in release mode.

The [fixed comparison program](../src/bin/walk-search.rs) starts with two perpendicular first arrows. The two partners are $(s,h,1,0)$ and $(k,u,0,1)$. All four horizontal coordinates range independently from −3 to 3. Among 2,401 candidates, 343 have the prescribed alternating pairings. Only four remain for each specified six-answer transcript. Direct vector addition measures two final walks and the inner product of the partners. The two numbers of distinct answers are 4 and 4 for the first transcript, 3 and 4 for the second.

For the 25 plane recipes the program searches for a minimum on a half-step grid, then takes one whole step to each side. It reports doubled positions to keep every operation integral. Both energies agree. The grid is limited to these fixtures.

This control was written for this article. For the full real fibre, including inputs outside any grid, see [Examples.lean](../../lean/SymplecticTomography/Examples.lean) and [Walks.lean](../../lean/SymplecticTomography/Walks.lean).
