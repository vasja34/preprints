# Follow the cards

**Website** <https://vasja34.github.io/preprints/math-SO/splitting-and-observation/>

[reference.py](reference.py) implements the [construction](../../splitting-and-observation.pdf#page=6) with nonempty words. From the extracted reader directory, run

```bash
python3 -IB src/python/reference.py
printf '%s\n' 'row BCABA' 'copy BAA BB' 'trial B BAA BB BB' 'pair C AA AAAA' | python3 -IB src/python/reference.py --stream
```

The first command checks the examples. The second reads one request per line and writes tab-separated fields. Each argument is a nonempty word of at most 32 letters from A, B and C. This bound protects the example programs. A malformed request stops the stream with exit 2. Earlier answers stand.

| Request | Returned fields in order | Example above |
|---|---|---|
| row W | Form, opposite form, zero light, switch | C · C · on · off |
| copy P X | Form of P acting on X, unshortened copies in order | BB · AABBBB |
| trial D X Y Z | X acting on Y, action of D on that result, form after adjoining Z, zero light, switch | BB · AA · C · on · off |
| pair U V W | Difference D, doubled D, W after undoing U, whether the pair suffices, constructed light at W, setting UA reduced, that light at UA on inputs A,A for boxes A and B | AA · AAAA · AAAA · no · on · A · off · on |

The zero light accepts only the neutral class. The switch starts off and flips at each A or B. The pair command builds a separate light from U and V. UA is a guaranteed omitted setting only when the pair fails. The trial and pair commands show the maker's calculations. In a sealed experiment only the chosen detector's answer is available.

## Where to look

- `scan` pushes or cancels a letter, keeping C for an exhausted stack. A trace includes the start. `steps` repeatedly appends the unchanged input to the previous answer.
- `raw` returns one copy for each position of the original recipe. `act` first reduces both arguments. The unshortened and reduced procedures agree by the [substitution argument](../../splitting-and-observation.pdf#page=5).
- `trial` returns the inner answer even for D equal to C. It always processes Z. Its optional callback receives one reduced word. It must return a Boolean and represent one fixed detector throughout the experiment. The caller supplies that promise.
- `screen` tries C, then successive prefixes of the residual row and their opposites. A neutral doubled instruction cannot reach any nonneutral target. See [why this terminates](../../splitting-and-observation.pdf#page=14).

[The independent Rust calculation](../rust/README.md) uses the integer interpretation. [The test suite](../../tests/test_cards.py) compares the entire returned records, including unreduced copies.
