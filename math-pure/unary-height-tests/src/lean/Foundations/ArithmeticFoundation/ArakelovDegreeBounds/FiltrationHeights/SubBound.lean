-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

theorem rel_eq_zero_rel_identity (A : M.toSubmoduleSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl
theorem rel_identity (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.matrix_eq_s, comap_one] using M.rel_map 1 A B
theorem rel_sup_left (A B : M.toSubmoduleSystem.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, rel_identity]
theorem rel_identity_anti {A B B' : M.toSubmoduleSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]
theorem rel_bound_enn_real {A A' : M.toSubmoduleSystem.Sub ι} (h : A ≤ A') (B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.rel_eq_zero_of_le h] using M.rel_bound_trans A A' B
theorem rel_bound (A : M.toSubmoduleSystem.Sub ι) {B B' : M.toSubmoduleSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.rel_eq_zero_of_le h] using M.rel_bound_trans A B B'
theorem rel_map_comap (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, rel_identity]
theorem rel_identity_matrix (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap t ⊥) := by rw [rel_map_comap, algebra_map_eq_i]
theorem rel_identity_sub_bound_filtration_heights (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap t ⊥) := by
  rw [rel_identity_matrix, ← M.rel_inf, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem rel_identity_enn_real (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ comap t ⊥) B := by
  rw [M.rel_identity_sub_bound_filtration_heights t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ comap t ⊥) (sup_le h inf_le_left),
    rel_sup_left]
theorem rel_identity_comap (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : (A ⊔ B) ⊓ comap t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← rel_identity, ← Sub.sub_direct_sum_submodules, M.rel_identity_sub_bound_filtration_heights t le_sup_right, h, sup_bot_eq, rel_identity]
theorem rel_identity_sub_bound [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel_identity_comap t (by rw [comap_submodule_eq_bot h, inf_bot_eq])
theorem rel_identity_filtration_heights (A B : M.toSubmoduleSystem.Sub ι) (A' B' : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.directSum A') (B.directSum B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toSubmoduleSystem.Sub ι) (X' : M.toSubmoduleSystem.Sub κ), (X.directSum X').map (matrixKroneckerMatrices R Sum.inl) = X := fun X X' =>
    a_eq_b fun y => by
      simp only [spec_iff_top, direct_sum_submodules_iff_inl, arithmetic_action_identity_kronecker_matrices]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toSubmoduleSystem.Sub ι) (X' : M.toSubmoduleSystem.Sub κ), (X.directSum X').map (matrixKroneckerMatrices R Sum.inr) = X' := fun X X' =>
    a_eq_b fun y => by
      simp only [spec_iff_top, direct_sum_submodules_iff_inl, arithmetic_action_identity_kronecker_matrices]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.directSum A') ((A ⊓ B).directSum A') = M.rel A B := by
    rw [← hl A A', rel_map_comap, hl]
    refine M.rel_identity_anti (a_eq_b fun x => ?_)
    simp only [iff_iff, direct_sum_submodules_iff_inl, submodule_system_iff_arithmetic_action, arithmetic_action_identity_kronecker_matrices]
    tauto
  have h₂ : M.rel ((A ⊓ B).directSum A') ((A ⊓ B).directSum (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel_map_comap, hr]
    refine M.rel_identity_anti (a_eq_b fun x => ?_)
    simp only [iff_iff, direct_sum_submodules_iff_inl, submodule_system_iff_arithmetic_action, arithmetic_action_identity_kronecker_matrices]
    tauto
  rw [← M.rel_inf, direct_sum_submodules_identity_order_on_submodules, M.rel_add (direct_sum_submodules_bound le_rfl inf_le_left) (direct_sum_submodules_bound inf_le_left le_rfl), h₁, h₂]
end MeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem subspace_rank_nonneg (A : M.Sub ι) : 0 ≤ rank A := ENNReal.toReal_nonneg
theorem pow_le_pow_left_succ_le_succ_le {A B : M.Sub ι} (h : A ≤ B) : rank A ≤ rank B := strict_mono_rank.monotone h
theorem eq_of_le_of_rank_ge {A B : M.Sub ι} (h : A ≤ B) (h' : rank B ≤ rank A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (strict_mono_rank hlt).not_ge h'
theorem rel_eq_sub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = rank A - rank B := by
  rw [rank, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (rel_distinct _ _) (rel_distinct _ _), rank,
    add_sub_cancel_right]
theorem rank_distance_of_le {A B : M.Sub ι} (h : B ≤ A) : RealValuedLattice.rankDistance A B = rank A - rank B := by
  rw [RealValuedLattice.rankDistance, sup_eq_left.2 h, inf_eq_right.2 h, sub_card_eq, sub_card_eq]
theorem sub_bound_filtration_heights (t : Matrix κ ι R) (A B : M.Sub ι) :
    RealValuedLattice.rankDistance (A.map t : M.Sub κ) (B.map t) + RealValuedLattice.rankDistance (A ⊓ SubmoduleSystem.Sub.comap t ⊥) (B ⊓ SubmoduleSystem.Sub.comap t ⊥) ≤
      RealValuedLattice.rankDistance A B := by
  simp only [RealValuedLattice.rankDistance, sub_card_eq]
  have h₁ := rank_eq_rank_map_add_rank_inf_ker t (A ⊔ B)
  have h₂ := rank_eq_rank_map_add_rank_inf_ker t (A ⊓ B)
  have h₃ := pow_le_pow_left_succ_le_succ_le (M := M) (SubmoduleSystem.Sub.le_inf_inf_le_left_le t A B)
  have h₄ : rank (A ⊓ SubmoduleSystem.Sub.comap t ⊥ ⊔ B ⊓ SubmoduleSystem.Sub.comap t ⊥) ≤ rank ((A ⊔ B) ⊓ SubmoduleSystem.Sub.comap t ⊥) :=
    pow_le_pow_left_succ_le_succ_le (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [SubmoduleSystem.Sub.sub_direct_sum_submodules] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
