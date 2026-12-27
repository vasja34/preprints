-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.MeasuredSubmoduleSystem
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SizeBound
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SurjectiveIff
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.WittVector

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_bound_trans (A B C : M.toSubmoduleSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := RelAddEdistTheory.rel_bound_trans M A B C
theorem rel_bound_to_measured_submodule_system (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := RelAddEdistTheory.rel_bound_to_measured_submodule_system M A B C
theorem rel_le_enn_real (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := RelAddEdistTheory.rel_le_enn_real M A B C
theorem rel_bound_finite_mass_submodule_system (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  RelAddEdistTheory.rel_bound_finite_mass_submodule_system M t A B
theorem rel_bound_rel_identity (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub κ) : M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  RelAddEdistTheory.rel_bound_rel_identity M t A B
end MeasuredSubmoduleSystem
namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R]
theorem surjective_eq_rel (M : MeasuredSubmoduleSystem.{u} R) (h : M.IsComplete) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelAddEdistTheory.surjective_eq_rel M h
def _root_.ArithmeticProofFramework.SubmoduleSystem.Hom.OverValuationConditionMeasuredSystems {M : SubmoduleSystem.{u} R} {N : MeasuredSubmoduleSystem.{u} R} (φ : M.Hom N.toSubmoduleSystem) : Prop :=
  ∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem IsComplete.exists_lim_sig {M : MeasuredSubmoduleSystem.{u} R} (h : M.IsComplete) {ι : Type} [Fintype ι]
    (A : ℕ → M.toSubmoduleSystem.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (RelAddEdistTheory.exists_lim_sig h (RelAddEdistTheory.cauchy_seq_iff_rel.2 hA)).imp fun _ => RelAddEdistTheory.filter_iff.1
theorem cauchy_seq_tendsto_const_nhds {M : MeasuredSubmoduleSystem.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubmoduleSystem.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.IsComplete :=
  RelAddEdistTheory.cauchy_seq_tendsto_const_nhds fun ι _ A hA => (h ι A (RelAddEdistTheory.cauchy_seq_iff_rel.1 hA)).imp fun _ => RelAddEdistTheory.filter_iff.2
theorem _root_.ArithmeticProofFramework.SubmoduleSystem.Hom.OverValuationConditionMeasuredSystems.cast_succ_eq_last {M : SubmoduleSystem.{u} R} {N P : CompleteMeasuredSubmoduleSystem.{u} R} {φ : M.Hom N.toSubmoduleSystem}
    (hφ : SubmoduleSystem.Hom.OverValuationConditionMeasuredSystems (N := N.toMeasuredSubmoduleSystem) φ) (ψ : M.Hom P.toSubmoduleSystem) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := RelAddEdistTheory.app_eq_rel hφ h
theorem rel_identity_over_valuation_condition (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd)
    (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) : M.rel (A.subMatrix t ⊔ B) B = M.rel A (B.subSubalgebraEnd t) :=
  (RelAddEdistTheory.rel_identity M _ B).trans (RelAddEdistTheory.rel_identity_subalgebra_end M t A B)
theorem rel_identity_to_measured_submodule_system (M : MeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι] (f : M.toSubmoduleSystem.subalgebraEnd) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.subRealValuedLattice f ⊔ B) B = M.rel A (B.subKillScalar f) :=
  (RelAddEdistTheory.rel_identity M _ B).trans (RelAddEdistTheory.rel_identity_to_submodule_system M f A B)
theorem rel_identity_measured_systems (M : MeasuredSubmoduleSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toSubmoduleSystem.Sub ι) :
    M.rel (SubmoduleSystem.Sub.pi A) (SubmoduleSystem.Sub.pi B) = ∑ j, M.rel (A j) (B j) := RelAddEdistTheory.rel_identity_measured_systems M A B
theorem rel_eq_card_rel_identity (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.mvPolynomialIffEval ι) (B.mvPolynomialIffEval ι) = Fintype.card ι * M.rel A B := RelAddEdistTheory.rel_eq_card_rel_identity M A B
theorem exists_submodule_system_over_valuation_condition (M : MeasuredSubmoduleSystem.{u} R) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem), SubmoduleSystem.Hom.OverValuationConditionMeasuredSystems (N := N.toMeasuredSubmoduleSystem) φ ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelAddEdistTheory.algebraic_independent_le_card M
theorem algebraic_independent_le_card (M : MeasuredSubmoduleSystem.{u} R) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.exists_submodule_system_over_valuation_condition
  ⟨N, φ, h.2⟩
end MeasuredSubmoduleSystem

end ArithmeticProofFramework
