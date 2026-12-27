# Mathematical Research Preprints

### Arithmetic Structures, Geometry and Information

**Vadim Moldavsky** · Independent Researcher  
[ORCID 0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785) · [Contact](mailto:vajsa34@gmail.com)

## Research overview

This repository collects research preprints in pure mathematics and mathematical physics, with a common emphasis on **reconstruction, identifiability, and the information content of mathematical observations**.

A central research direction investigates numerical absolute shtukas and their internal arithmetic geometries: how rational, local, and special-fibre structures interact, which observations determine their marked submodule systems, and which information remains inaccessible. Related investigations establish sharp measurement bounds in symplectic tomography, exact harmonic reconstruction of arithmetic objects, and optimal asymptotic costs in quantum information theory.

The programme combines mathematical constructions, proofs, explicit counterexamples, reconstruction algorithms, formalization in Lean 4, and reproducible computational experiments. Each paper is accompanied by an illustrated exposition and an interactive offline laboratory.

## Preprints and principal results

### Pure mathematics

#### 1. Absolute Shtukas over Spec ℤ: Which Data Determine the Object?

*Arithmetic geometry · Local-to-global structures · Identifiability*

Constructs a numerical absolute shtuka from compatible rational, local, and special-fibre systems, building on prior existence results. The paper investigates the inverse problem for these structures.

- **Non-uniqueness:** a continuum of distinct realizations agrees on all prescribed reduction ranks and any finite menu of nonzero integer multipliers at each prime.
- **Recognition:** under explicit generation, minimality, Frobenius and rigidity hypotheses, complete synchronized dyadic threshold observations determine a unique marked isomorphism of the distinguished submodule systems.
- **Carrier obstruction:** even complete marked observations need not determine the cardinality of the underlying vector carriers.

[Paper](math-pure/absolute-shtuka/absolute-shtuka.pdf) · [Illustrated companion](math-pure/absolute-shtuka/absolute-shtuka-companion.pdf) · [Project](math-pure/absolute-shtuka/) · [Proof index](math-pure/absolute-shtuka/src/lean/results.csv)

#### 2. Can Yes-or-No Questions Recover an Arithmetic Geometry?

*Arithmetic Gaussian geometry · Binary observations · Structural recognition*

Develops a method for recovering quantitative geometric information from qualitative threshold observations. Under the stated internal minimality and balance hypotheses, one-way preservation of affirmative unary height tests forces equality of the measured heights and yields a unique marked comparison on the rebuilt carriers. Explicit finite-resolution bounds and refusal certificates quantify the limitations of finite tests.

[Paper](math-pure/unary-height-tests/unary-height-tests.pdf) · [Illustrated companion](math-pure/unary-height-tests/unary-height-tests-companion.pdf) · [Project](math-pure/unary-height-tests/) · [Proof index](math-pure/unary-height-tests/src/lean/results.csv)

#### 3. Beyond Fixed Marks: Cantor Carrier Obstructions, Depth Limits, and One-Prime Reductions (Part II)

*Countable coverage · Local reconstruction · Obstruction theory*

Extends the preceding recognition theory using countable coverage tests and variable local thresholds. Explicit schedules distinguish strict and non-strict rank inequalities and recover marked rational comparisons across primes. Under approximation hypotheses, shifted integral-image tests recover directed local lengths. The paper also classifies information lost at fixed depth and height ceilings, constructs obstructions to exact integral presentation under rescaling, and characterizes complete scalar menus for a family of finite-depth models.

[Paper](math-pure/beyond-fixed-marks/beyond-fixed-marks.pdf) · [Illustrated companion](math-pure/beyond-fixed-marks/beyond-fixed-marks-companion.pdf) · [Project](math-pure/beyond-fixed-marks/) · [Proof index](math-pure/beyond-fixed-marks/src/lean/results.csv)

#### 4. Why One More Measurement Is Unavoidable with Lengths Alone

*Symplectic geometry · Tomography · Measurement complexity*

Establishes exact deterministic measurement budgets for positive symplectic Gram matrices of order $2g$. Writing $d=g(g+1)$, the optimal numbers of exact scalar observations are:

| Observation model | Minimum |
|---|---:|
| Quadratic energies, allowing adaptive queries | $d+1$ |
| Mixed lengths and angles | $d$ |
| Original-vector angles, modulo reciprocal pairwise rescaling | $g^2$ |
| Angles allowing vector sums | $d$ |

The paper gives explicit inverse algorithms and realizes both energy and joint-intersection measurements inside a single numerical absolute shtuka. Complete individual rank profiles can coincide while joint intersection ranks distinguish the hidden structures. These are exact-query bounds, not statistical sample-complexity bounds.

[Paper](math-pure/symplectic-tomography/symplectic-tomography.pdf) · [Illustrated companion](math-pure/symplectic-tomography/symplectic-tomography-companion.pdf) · [Project](math-pure/symplectic-tomography/) · [Proof index](math-pure/symplectic-tomography/src/lean/results.csv)

#### 5. What a Missing Point Reveals: Single-Harmonic Tomography of Cubic Lifts (p ≥ 41 vs p = 37)

*Number theory · Finite fields · Harmonic reconstruction*

Studies the recovery of coefficients of smooth cubic lifts $y^2=x^3+Ax+B$ over prime-power residue rings. For every prime $p\geq41$, a direction chosen from the known smooth reduction permits recovery of both lifted coefficients from one exact harmonic value at arbitrary lift depth. At $p=37$, an explicit smooth reduction defeats every individual primitive direction, while two suitable directions suffice. The paper supplies digit-by-digit reconstruction, response validation, and precision and encoding analysis. An exact harmonic value is not a fixed-size numerical observation.

[Paper](math-pure/cubic-lifts/cubic-lifts.pdf) · [Illustrated companion](math-pure/cubic-lifts/cubic-lifts-companion.pdf) · [Project](math-pure/cubic-lifts/) · [Proof index](math-pure/cubic-lifts/src/lean/results.csv)

### Mathematical physics

#### 6. What Does It Cost to Borrow Entanglement? Sharp Asymptotics of Catalytic Weight Replication

*Quantum information · Entanglement catalysis · Entropy · Asymptotic analysis*

Determines the optimal leading Euclidean error for pure-state entanglement borrowing with local isometries, clean registers, no communication, and a catalyst of Schmidt rank at most $n$. For target entropy $H$ in nats and fixed target alphabet size $m$, the result is

$$
\varepsilon_n = \frac{\pi H}{\log n} + O_m((\log n)^{-3/2}).
$$

A universal shifted-sine catalyst attains the leading rate uniformly over the target simplex. When an input pair is supplied, the absolute entropy difference replaces $H$; for fixed distinct spectra with equal entropy, the first unequal information moment determines the optimal power of inverse log rank. The main entropy theorem is independent of absolute shtukas.

[Paper](math-physics/borrowing-entanglement/borrowing-entanglement.pdf) · [Illustrated companion](math-physics/borrowing-entanglement/borrowing-entanglement-companion.pdf) · [Project](math-physics/borrowing-entanglement/) · [Proof index](math-physics/borrowing-entanglement/src/lean/results.csv)

#### 7. No Uniform Hilbert Embedding for Marked Balls of an Absolute Shtuka — Sharp Bounds for Prescribed Pairs

*Metric geometry · Hilbert spaces · Absolute shtukas*

The paper asks how far apart prescribed pairs can remain when a map into Hilbert space must keep every allowed step short.

[Paper](math-physics/local-hilbert/local-hilbert.pdf) · [Illustrated companion](math-physics/local-hilbert/local-hilbert-companion.pdf) · [Project](math-physics/local-hilbert/) · [Proof index](math-physics/local-hilbert/src/lean/results.csv)

## The absolute shtuka research programme

The first three papers develop the construction and recognition of marked arithmetic structures. Symplectic tomography provides a concrete application: an arithmetic realization of two observation models with provably different optimal measurement budgets. Cubic-lift tomography develops a complementary arithmetic inverse problem. Entanglement borrowing connects to the programme through weight replication and Gaussian rank geometry, while its principal asymptotic theorem stands independently.

The broader objective is to understand which mathematical structures can be recovered from internal relations of numerical absolute shtukas, including the object denoted by $\Omega'$ in the symplectic tomography paper.

Important open directions include unrestricted carrier reconstruction, comparison of independently constructed minimal realizations, full motivic reconstruction and gluing, optimal predetermined energy designs in higher dimensions, and sharp constants beyond the first information moment. The existing conditional recognition theorems do not establish universal uniqueness or a full motivic reconstruction theorem.

## Research materials and reproducibility

| Resource | Purpose |
|---|---|
| Research PDF | Definitions, theorems, proofs, algorithms and references |
| Illustrated companion | Intuitive explanations and worked examples |
| `dashboard.html` | Interactive offline experiments |
| `src/lean/` | Formal definitions, proofs and indexed declarations |
| `src/python/`, `src/rust/` | Reference implementations and computational controls |
| `tests/README.md` | Dependencies, verification procedures and limitations |
| `visualizations/` | Mathematical illustrations and SVG graphics |

Clone the repository and enter the relevant project directory:

```bash
git clone https://github.com/vasja34/preprints.git
cd preprints/math-pure/symplectic-tomography
bash src/verify_results.sh --quick
```

For the full verification procedure, including Lean compilation and kernel checks, follow the project's test guide and run:

```bash
bash src/verify_results.sh
```

Quick mode does not certify the Lean proofs. Formal verification concerns the elaborated statements under their formal assumptions; their correspondence to the intended mathematical claims must also be examined. Open `dashboard.html` locally to use the interactive experiments.

## Repository organization

| Area | Contents |
|---|---|
| [Pure mathematics](math-pure/) | Five research projects |
| [Mathematical physics](math-physics/) | Two research projects |
| [Mathematical biology](math-biology/) | Reserved for future work |
| [Mathematical chemistry](math-chemistry/) | Reserved for future work |

## Research status, citation and feedback

These manuscripts are research preprints. The individual papers document their assumptions, proof scope, computational evidence, prior literature and unresolved questions. Historical priority and originality remain subject to independent assessment.

Vadim Moldavsky is the corresponding researcher. The manuscripts acknowledge AI assistance from Codex GPT-6.3 Astra Max. Please cite the individual paper using its bibliographic entry and version or date.

Independent verification, mathematical corrections, counterexamples and scientific discussion are welcome.

**Correspondence:** [vajsa34@gmail.com](mailto:vajsa34@gmail.com)  
**ORCID:** [0009-0003-6223-4785](https://orcid.org/0009-0003-6223-4785)
