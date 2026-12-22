module

public import UnaryHeights.Realization.Contract

@[expose] public section

noncomputable section
namespace IntegralRealization
open ArithmeticProofFramework RankConstruction RankConstruction.Hull GaussianModel

-- All factors are explicit terms. No arithmetic object is passed to the construction.
def build : ArithmeticGaussianGeometry :=
  let z := normalLimit (liftLimit (expand (GaussianModel.initial coordinates)))
  let d := chart z
  minimal (normalize (assemble z d (fun p => geometric p (d p))))

theorem same_build : build = omega := rfl

theorem minimal_arithmetic :
    Arithmetic (forget build) ∧ FixedRanks build ∧
    (∀ p, Generated build p ∧ ¬HasSymmetry build p) ∧
    (∀ p, ∃! f, LiftLaw build p f) ∧
    (∀ p, ∃! _ : Operator (thin p), True) ∧
    (∀ r : System, FixedRanks (model r) ↔
      ∃! f : ∀ l, Arrow build (model r) l, ∀ l, Marked r l (f l)) ∧
    (∀ r : System, FixedRanks (model r) → ∀ p, Generated (model r) p ↔
      ∃! f : Arrow build (model r) p, Strict r p f) :=
  ⟨check_laws build,frobenius,fun p => ⟨generated p,no_symmetry _ p (generated p)⟩,
    lift_unique build,fun p => ⟨canonical p,trivial,fun g _ => operator_unique p g⟩,
    universal,fun r h p => minimal_unique p r h⟩

-- The conclusion is stated without any input assumption.
theorem closed_witness :
    ∃ B : ArithmeticGaussianGeometry, Arithmetic (forget B) ∧ FixedRanks B ∧
      ∀ p, Generated B p ∧ ¬HasSymmetry B p :=
  ⟨build,minimal_arithmetic.1,minimal_arithmetic.2.1,minimal_arithmetic.2.2.1⟩

end IntegralRealization
