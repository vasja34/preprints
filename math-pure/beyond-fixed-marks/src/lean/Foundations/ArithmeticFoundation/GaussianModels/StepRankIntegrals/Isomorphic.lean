-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SMembership
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.GenDirectSumSubmodules

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace GenDirectSumSubmodulesMatrixSubCases
variable {R : Type} [CommRing R] {A : Type}

theorem sub_eq_submodule_system_isomorphic {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → GenDirectSumSubmodulesMatrixSubCases R A Unit)
    (B : GenDirectSumSubmodulesMatrixSubCases R A ρ) : ∃ E : GenDirectSumSubmodulesMatrixSubCases R A ρ, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = SubmoduleSystem.Sub.isUnitGtElim v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold SubmoduleSystem.Sub.isUnitGtElim
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).specialize_direct_sum E).map (fromCols (of fun j _ => v j i) 1) (matrix_from_cols _), fun M U => ?_⟩
    simp only [GenDirectSumSubmodulesMatrixSubCases.eval]
    rw [SubmoduleSystem.Sub.direct_sum_submodules_identity, SubmoduleSystem.Sub.matrix_eq_s, hE, Finset.sup_insert, sup_assoc]
    rfl
end GenDirectSumSubmodulesMatrixSubCases

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem SubConditionClosedSubmoduleSystem.isomorphic_impl {s : Set (T.Sub ι)} (h : T.SubConditionClosedSubmoduleSystem s S) (h' : T.SubConditionClosedSubmoduleSystem s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_scale_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_identity]
  exact rel_distinct_s_membership (isom_mem φ hS) (h_s_tendsto_mem φ (T.pow_mem ι))

theorem tendsto_gt_isomorphic {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toMeasuredSubmoduleSystem.CondSuccCondition l A fun _ => T.subInProof φ S) : Tendsto (fun t => T.normLeN (A t) φ) l (𝓝 (T.normLeN S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_scale_ne_top hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.scale φ (T.o.pow ι))) h) (fun t => T.rel_bound_enn_real (le t) _)
    fun t => (T.rel_bound_trans _ (T.subInProof φ S) _).trans_eq ?_
  rw [subInProof, T.rel_identity]

theorem submodule_system_gt_isomorphic {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toMeasuredSubmoduleSystem.CondSuccCondition l (A i) fun _ => T.subInProof φ (B i)) :
    T.toMeasuredSubmoduleSystem.CondSuccCondition l (fun t => SubmoduleSystem.Sub.isUnitGtElim v fun i => A i t) fun _ => T.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v B) := by
  refine MeasuredSubmoduleSystem.CondSuccCondition.sup_gt fun i hi => .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm (h i) (.of_forall fun t => ?_)
  refine le_trans (T.rel_bound _ ?_) (T.rel_bound_finite_mass_submodule_system (of fun j _ => v j i) _ _)
  rw [subInProof, SubmoduleSystem.Sub.sub_direct_sum_submodules, ← map_matrix_eq_units φ _ h_ss_identity_mem]
  exact sup_le_sup (Finset.le_sup (f := fun i => SubmoduleSystem.Sub.columnImage (fun j => v j i) (B i)) hi)
    ((monotone_in_proof φ (T.map_mem_C _ _ h_ss_identity_mem) h_ss_identity_mem).2 (SubmoduleSystem.Sub.arithmetic_action_sum_mem_le _ _))

theorem rel_identity_isomorphic (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.normLeN (T.o.pow ι ⊓ S) φ = (T.rel S (T.scale φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.scale φ (T.o.pow ι) ≤ T.o.pow ι := T.scale_le φ hφ _ h_ss_identity_mem
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.scale φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.scale φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.rel_identity_anti (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.rel_inf, T.rel_inf, e'] at e
  rw [e, ENNReal.toReal_add (rel_distinct_range_gt_rel hS) (rel_scale_ne_top ((T.C ι).inf_mem h_ss_identity_mem hS) φ), add_sub_cancel_left,
    normLeN]
end ClosedSubmoduleSystem

end ArithmeticProofFramework
