-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem scalar_column_image_eq_matrix (q : R) (U : M.Sub Unit) : U.columnImage (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [columnImage]
  congr 1
  ext
  simp
theorem submodule_system_eq_u (U : M.Sub Unit) : U.columnImage (fun _ : Unit => 1) = U := by rw [scalar_column_image_eq_matrix, one_smul, matrix_eq_s]
theorem scalar_column_image_identity_s_membership (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    isUnitGtElim v U = (U false).columnImage (fun j => v j false) ⊔ (U true).columnImage fun j => v j true := by
  simp [isUnitGtElim, sup_comm]
theorem matrix_eq_u (U : M.Sub Unit) : isUnitGtElim (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [isUnitGtElim] using submodule_system_eq_u U
theorem matrix_eq_inl (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem matrix_identity_tagged_functional_realization [DecidableEq ρ] (U : M.Sub Unit) : isUnitGtElim (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (mono_identity _ (n_identity U).ge).trans (arithmetic_action_sum_mem_le _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => columnImage (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine scalar_column_image_iff.2 ⟨x i, aeval_mem_submodule_fix_sub.1 hx i, funext fun j => ?_⟩
    simp [Matrix.one_apply, Pi.single_apply]
end SubmoduleSystem.Sub

theorem GenDirectSumSubmodulesMatrixSubCases.polynomial_eq_algebra_map {R : Type} [CommRing R] {A B : Type} {M : SubmoduleSystem.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : GenDirectSumSubmodulesMatrixSubCases R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∃ e' : GenDirectSumSubmodulesMatrixSubCases R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | specialize_direct_sum _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.specialize_direct_sum b, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ha]⟩
  | elimFromRows t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.elimFromRows t b, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ha, hb]⟩

theorem GenDirectSumSubmodulesMatrixSubCases.l_identity_s_membership {R : Type} [CommRing R] {A : Type} {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((GenDirectSumSubmodulesMatrixSubCases.gen a).specialize_direct_sum (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [GenDirectSumSubmodulesMatrixSubCases.eval, SubmoduleSystem.Sub.direct_sum_submodules_identity, SubmoduleSystem.Sub.matrix_eq_s]

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_distinct_s_membership (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_bound_trans S _ S')

theorem rel_identity_unit_translation (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toLatticeSystem.logIndex (S ⊔ S') - T.toLatticeSystem.logIndex S' := by
  rw [← comap_distinct_eq_integral_identity ((T.L ι).sup_mem hS hS') hS', comapDistinct, T.rel_identity, T.rel_eq_zero_of_le le_sup_right]
  simp

theorem s_identity_s_membership (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toLatticeSystem.logIndex S' ≤ T.toLatticeSystem.logIndex S) : S = S' := by
  by_contra hNeInProof
  exact (T.toLatticeSystem.strict_mono_gt_integral_identity ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne hNeInProof)).not_ge h

theorem isom_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS
theorem sub_le_sup_left_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.C ι := T.L_le_C ι (isom_mem φ hS)
theorem is_admissible_refl_le (φ : ℝ) (S : T.Sub ι) : S ≤ T.subInProof φ S := le_sup_left
theorem shift_monotone_le {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ' S ≤ T.subInProof φ S :=
  sup_le_sup_left (sub_add_cancel_sub_nonneg_le h h_ss_identity_mem) S

theorem s_membership_to_lattice_system (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toLatticeSystem.logIndex (T.subInProof φ S)) : S ∈ T.L ι := by
  rw [rel_iff hS, T.rel_eq_iSup_rel_sup_scale _ h_ss_identity_mem S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toLatticeSystem.logIndex (T.subInProof 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.subInProof φ S ≤ T.subInProof 0 S := shift_monotone_le φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.scale φ (T.o.pow ι) ≤ T.subInProof 0 S :=
    sup_le (sup_le (le_sup_of_le_right (s_identity h_ss_identity_mem).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.rel_bound_enn_real e _).trans ?_
  have h₀ := isom_mem 0 hS
  have h₁ := isom_mem φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (rel_distinct_s_membership h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (rel_identity_unit_translation h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end ClosedSubmoduleSystem

end ArithmeticProofFramework
