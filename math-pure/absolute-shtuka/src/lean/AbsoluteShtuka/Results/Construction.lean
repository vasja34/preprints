module

public import AbsoluteShtuka.Results.Statement

@[expose] public section


/-!
The witness comes from the construction in Assembly. No pre-existing
arithmetic object is a parameter of the construction or its conclusion.
-/
noncomputable section

namespace AbsoluteShtuka
open ArithmeticProofFramework

/-- Direct comparison of the two presentations of the Frobenius condition. -/
theorem fixed_ranks_iff (A : ArithmeticGaussianGeometry) : AbsoluteShtuka.Ranks.FixedRanks A ↔ ImageRanks A := Iff.rfl

/-- The one object used for both parts of the conclusion. -/
def witness : ArithmeticGaussianGeometry := AbsoluteShtuka.Construction.omega

/-- All arithmetic laws on the data of this witness. -/
theorem arithmetic : AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget witness) :=
  AbsoluteShtuka.Laws.check_laws witness

/-- All finite rectangular tests over the algebraic closure at every prime. -/
theorem image_ranks : ImageRanks witness :=
  (fixed_ranks_iff witness).mp AbsoluteShtuka.Construction.frobenius

/-- The explicit joint conclusion. There is only one existential binder. -/
theorem exists_arithmetic_shtuka :
    ∃ A : ArithmeticGaussianGeometry, AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget A) ∧ AbsoluteShtuka.Ranks.FixedRanks A :=
  ⟨witness, arithmetic, (fixed_ranks_iff witness).mpr image_ranks⟩

theorem existence : Existence := exists_arithmetic_shtuka

end AbsoluteShtuka
