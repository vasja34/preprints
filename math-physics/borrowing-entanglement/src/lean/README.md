# Proof guide

**Website** <https://vasja34.github.io/preprints/math-physics/borrowing-entanglement/>

Begin with [the printed theorem](../../borrowing-entanglement.pdf#page=2) and [its Lean statement](Borrowing/Uniform.lean). In [results.csv](results.csv), find `Borrowing.uniform_entropy_estimate` and follow the source line. Check what the alphabet, log rank and sorted distance quantify over before reading the proof. [Physics](Borrowing/Physics.lean) relates the sorted optimum to complex local isometries. [Quantile](Borrowing/Quantile.lean) treats two lists at the same position. [Hierarchy](Borrowing/Hierarchy.lean) treats the first unequal information moment for a fixed pair.

[Borrowing.lean](Borrowing.lean) imports the research development. [Borrowing.All](Borrowing/All.lean) adds the exercises. The index lists definitions and structures alongside theorems. A definition fixes meaning and is not an extra proved assertion. Each entry gives a location and the root under which to inspect it.

## Run from the extracted folder

Use Bash, Git, Python 3.12, Elan and Lean 4.37.1 with Lake and leanchecker. The [toolchain](lean-toolchain), [project](lakefile.toml) and [lock](lake-manifest.json) fix the versions, including Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

```bash
python3 -IB tests/lean/verify.py --sources
bash src/verify_results.sh --lean
```

The first command checks sources only. The second copies the project to fresh storage, builds it and checks both import closures. For an offline run, first install the toolchain and prepare the clean pinned dependency checkouts. Set `SHTUKA_PACKAGES` to the absolute directory containing `mathlib` and its sibling packages. Alternatively use `src/lean/.lake/packages` or the folder named by the SHA-256 of the lock under `$XDG_CACHE_HOME/absolute-shtuka/lean-deps`. Append `--offline`. Article build products are never required as inputs.

Read `formal-verification.txt` and the two subdirectories under `lean` in the announced run directory. Check the signatures, module lists, environment audits, axiom reports and fresh replay logs separately. Allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. [Verification details](../../tests/README.md).

## Scope

The main discrete estimate does not assume that a continuous profile can be sampled with negligible error. The optional transport argument has separate [finite](Borrowing/Transport.lean) and [continuous](Borrowing/CappedFlow.lean) statements. Its sampling estimates and integrated remainder require the printed argument. [Surface](Borrowing/Surface.lean) compares kernels under explicit hypotheses. The identification of the geometric model and its limiting law is on paper. The aligned rank example does not settle sharpness under full invariance. No kernel replay establishes novelty, physical implementation or numerical accuracy.
