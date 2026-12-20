module

public import AbsoluteShtuka
public import AbsoluteShtuka.Realization.ScalarComparison
public import AbsoluteShtuka.Realization.OmegaPrime

@[expose] public section


/-!
The two realizations share a numerical starting point. The later object has
a different presentation. We compare their observations, then discharge
both specifications on the stronger witness. No identification of the
two underlying carriers is assumed.
-/
noncomputable section
namespace AbsoluteShtuka.NumericalBridge

open ArithmeticProofFramework
open AbsoluteShtuka.Realization

/-- This equality is about the *starting* point of the second realization. -/
theorem common_start : canon = AbsoluteShtuka.witness := rfl

/-- The two sets of numerical requirements on packaged data agree.
The input type already contains the arithmetic structure. -/
theorem same_test (A : ArithmeticGaussianGeometry) :
    Spec.Axioms (Spec.data A) ↔
      AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget A) ∧
      Correspondence.ImageTest (AbsoluteShtuka.Laws.forget A) := by
  constructor
  · intro h
    exact ⟨AbsoluteShtuka.Laws.check_laws A, h.frobenius⟩
  · intro h
    exact {
      A1 := Spec.analytic A.toGaussianGeometry
      A2 := A.prod
      A3 := A.dense
      A4 := Spec.local_law A
      A5 := Spec.product_all A
      A6 := fun p => ⟨Spec.analytic (A.res p), A.rank_red p, A.red_step_F p,
        A.red_act p, A.red_directSum p, A.map_red_le_and_rel_le p⟩
      frobenius := h.2 }

/-- Any verified witness passes the numerical definition on its own data. -/
theorem numerical {A : ArithmeticGaussianGeometry} (h : AbsoluteShtuka.Realization.Verified A) :
    AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget A) ∧
    Correspondence.ImageTest (AbsoluteShtuka.Laws.forget A) :=
  (same_test A).mp h.arithmetic

/-- The construction also passes the supplementary arithmetic tests. -/
theorem starting_axioms : Spec.Axioms (Spec.data AbsoluteShtuka.witness) :=
  (same_test _).mpr ⟨AbsoluteShtuka.arithmetic, AbsoluteShtuka.image_ranks⟩

/-- Only the rational part is identified here. -/
theorem rational_data : AbsoluteShtuka.Realization.Ω.toGaussianGeometry = AbsoluteShtuka.witness.toGaussianGeometry := rfl

/-- No prime, rectangular matrix or distinguished rational subspace is excluded.
Local restriction leaves these images unchanged. -/
theorem profile (p : Nat.Primes) {I J : Type} [Fintype I] [Fintype J]
    (t : Matrix J I (AlgebraicClosureZMod p)) (S : AbsoluteShtuka.witness.M.Sub I) :
    ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (AbsoluteShtuka.Realization.Ω.res p).M) ((AbsoluteShtuka.Realization.Ω.red p S).map t) =
    ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M := (AbsoluteShtuka.witness.res p).M) ((AbsoluteShtuka.witness.red p S).map t) :=
  AbsoluteShtuka.Realization.omega_profile p t S

/-- A single explicit term satisfies the additional conditions, the
numerical definition, and the half-step conclusion at every prime. -/
theorem one_realization :
    AbsoluteShtuka.Realization.Verified AbsoluteShtuka.Realization.Ω ∧
    AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget AbsoluteShtuka.Realization.Ω) ∧
    AbsoluteShtuka.Ranks.FixedRanks AbsoluteShtuka.Realization.Ω ∧
    ∀ p : Nat.Primes, AbsoluteShtuka.Realization.VectorFrobenius AbsoluteShtuka.Realization.Ω p ∧ HalfStep AbsoluteShtuka.Realization.Ω p :=
  ⟨AbsoluteShtuka.Realization.verified, (numerical AbsoluteShtuka.Realization.verified).1, (numerical AbsoluteShtuka.Realization.verified).2,
   fun p => ⟨AbsoluteShtuka.Realization.verified.vector p, half_step AbsoluteShtuka.Realization.Ω p⟩⟩

#print axioms common_start
#print axioms same_test
#print axioms numerical
#print axioms starting_axioms
#print axioms rational_data
#print axioms profile
#print axioms one_realization
end AbsoluteShtuka.NumericalBridge
