-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_le {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => aeval_mem_submodule_fix_sub.2 fun i => h (aeval_mem_submodule_fix_sub.1 hx i)

theorem direct_sum_submodules_identity_rel_bound (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).directSum (pow κ U) :=
  a_eq_b fun x => by simp only [aeval_mem_submodule_fix_sub, direct_sum_submodules_iff_inl, Sum.forall]

theorem comap_submodule_identity_rel_bound [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).comap t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (comap_submodule_iff_s_identity.1 (arithmetic_action_sum_mem_le t U))
  rw [← arithmetic_action_eq_eval (R := R) x, ← h, arithmetic_action_identity]
  exact arithmetic_action_sum_mem_le s U ⟨_, hx, rfl⟩
end SubmoduleSystem.Sub

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

theorem rel_identity_rel_bound (e : ι ≃ κ) (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : matrixKroneckerMatrices R e.symm * (matrixKroneckerMatrices R e.symm).transpose = 1 := matrix_eq_one_filtration_heights e.symm.injective
  have h₂ : (matrixKroneckerMatrices R e.symm).transpose * matrixKroneckerMatrices R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← pow_eq_obj h₁ U, ← pow_eq_obj h₁ V, M.rel_identity_sub_bound h₂]

theorem rel_eq_card (ι : Type) [Fintype ι] (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.rel_identity_rel_bound e, ih, Fintype.card_congr e]
  · rw [M.rel_eq_zero_of_le (s_identity_lattice_systems_and_degrees _ _).le]; simp
  · intro α _ ih
    rw [M.rel_identity_rel_bound (Equiv.optionEquivSumPUnit.{0} α).symm, direct_sum_submodules_identity_rel_bound, direct_sum_submodules_identity_rel_bound, M.rel_identity_filtration_heights, ih, n_identity,
      n_identity, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem rel_identity_trans {A C : M.toSubmoduleSystem.Sub ι} (h : A ≤ C) (B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_identity, sup_right_comm, sup_eq_right.2 h, M.rel_sup_left]

theorem rel_bound_lattice_systems_and_degrees (A B N : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.rel_bound_trans (A ⊔ B) (A ⊔ N) N
    rwa [M.rel_identity_trans le_sup_left, M.rel_identity] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.rel_inf B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.rel_identity]
    exact add_le_add (M.rel_bound _ (sup_le_sup inf_le_left inf_le_right)) (M.rel_bound _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem rel_bound_matrix (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) {N : M.toSubmoduleSystem.Sub ι} {N' : M.toSubmoduleSystem.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ comap t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf A N, M.rel_identity_enn_real t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.rel_bound _ ((mono_identity t inf_le_right).trans h)) (M.rel_bound _ inf_le_right)
end MeasuredSubmoduleSystem

end ArithmeticProofFramework
