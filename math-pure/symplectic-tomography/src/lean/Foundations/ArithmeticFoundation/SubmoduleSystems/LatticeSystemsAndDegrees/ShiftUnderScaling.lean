-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ClosedSubmoduleSystem
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.StrictSupLeSupRightTheory
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem shift_identity_shift_under_scaling (t : ℝ) (hS : S ∈ T.L ι) : T.scale t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.scale_eq_shift_neg t ⟨S, hS⟩

theorem h_s_tendsto_mem (t : ℝ) (hS : S ∈ T.L ι) : T.scale t S ∈ T.L ι := by
  rw [shift_identity_shift_under_scaling t hS]
  exact Subtype.prop _

theorem add_identity_shift_under_scaling (s t : ℝ) (hS : S ∈ T.L ι) : T.scale (s + t) S = T.scale s (T.scale t S) := by
  rw [shift_identity_shift_under_scaling _ hS, shift_identity_shift_under_scaling t hS, T.scale_eq_shift_neg, neg_add, T.shift_add]

theorem s_identity_shift_under_scaling (hS : S ∈ T.L ι) : T.scale 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [shift_identity_shift_under_scaling _ hS, neg_zero, h]

theorem shift_identity_hs_le (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.scale t S ≤ T.scale t S' := by
  rw [shift_identity_shift_under_scaling t hS, shift_identity_shift_under_scaling t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem rel_identity_shift_under_scaling (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.scale t S) (T.scale t S') = T.rel S S' := by
  rw [shift_identity_shift_under_scaling t hS, shift_identity_shift_under_scaling t hS', T.rel_shift_shift]

theorem shift_identity_matrix_eq (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.scale t (S.map g ⊔ B) = (T.scale t S).map g ⊔ T.scale t B := by
  rw [shift_identity_shift_under_scaling t (T.map_sup_mem g S hS B hB), shift_identity_shift_under_scaling t hS, shift_identity_shift_under_scaling t hB]
  exact T.shift_map_sup (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem h_s_mem_shift_under_scaling (φ : ℝ) : T.scale φ (T.o.pow ι) ∈ T.L ι := h_s_tendsto_mem φ (T.pow_mem ι)

theorem add_identity_matrix_z_mod (t φ : ℝ) : T.scale t (T.scale (φ - t) (T.o.pow ι)) = T.scale φ (T.o.pow ι) := by
  rw [← add_identity_shift_under_scaling _ _ (T.pow_mem ι), add_sub_cancel]

theorem sub_sub_cancel_pow_bound_le {φ φ' : ℝ} (h : φ ≤ φ') : T.scale φ' (T.o.pow ι) ≤ T.scale φ (T.o.pow ι) := by
  rw [← add_identity_matrix_z_mod (φ' - φ) φ', sub_sub_cancel]
  exact T.scale_le _ (sub_nonneg.2 h) _ (T.L_le_C ι (h_s_mem_shift_under_scaling φ))

theorem sup_eq_right_submodule_system_le (φ : ℝ) (g : Matrix κ ι ℤ) : (T.scale φ (T.o.pow ι)).map g ≤ T.scale φ (T.o.pow κ) := by
  have h := shift_identity_matrix_eq φ g (T.pow_mem ι) (T.pow_mem κ)
  rw [sup_eq_right.2 (SubmoduleSystem.Sub.arithmetic_action_sum_mem_le g T.o)] at h
  exact le_sup_left.trans h.ge

theorem h_s_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS

theorem is_admissible_refl_le (φ : ℝ) (S : T.Sub ι) : S ≤ T.subInProof φ S := le_sup_left

theorem le_sup_right_le_shift_under_scaling (φ : ℝ) (S : T.Sub ι) : T.scale φ (T.o.pow ι) ≤ T.subInProof φ S := le_sup_right

theorem sup_le_sup_right_le (φ : ℝ) (h : S ≤ S') : T.subInProof φ S ≤ T.subInProof φ S' := sup_le_sup_right h _

theorem shift_monotone_le {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ' S ≤ T.subInProof φ S := sup_le_sup_left (sub_sub_cancel_pow_bound_le h) _

theorem sup_assoc_sup_eq_right_eq_isometric_direct_sums {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ (T.subInProof φ' S) = T.subInProof φ S := by
  rw [subInProof, subInProof, subInProof, sup_assoc, sup_eq_right.2 (sub_sub_cancel_pow_bound_le h)]

theorem sub_identity_sub_eq_app (t φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ (T.scale t S) = T.scale t (T.subInProof (φ - t) S) := T.scale_sup_scale t φ S hS

theorem monotone_submodule_system_eq (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.subInProof φ (S.map g) = (T.subInProof φ S).map g ⊔ T.scale φ (T.o.pow κ) := by
  rw [subInProof, subInProof, SubmoduleSystem.Sub.sub_direct_sum_submodules, sup_assoc, sup_eq_right.2 (sup_eq_right_submodule_system_le φ g)]

theorem rel_identity_shift_add_bot_mem (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.subInProof n S) (T.subInProof n S') := by
  rw [T.rel_eq_iSup_rel_sup_scale S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toMeasuredSubmoduleSystem.rel_identity (T.subInProof n S), subInProof, subInProof, ← sup_sup_distrib_right]

theorem monotone_gt_rel (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.subInProof φ S) (T.subInProof φ S') := fun φ φ' h => by
  have := T.toMeasuredSubmoduleSystem.rel_le_enn_real (T.subInProof φ' S) (T.subInProof φ' S') (T.scale φ (T.o.pow ι))
  change T.rel (T.subInProof φ (T.subInProof φ' S)) (T.subInProof φ (T.subInProof φ' S')) ≤ _ at this
  rwa [sup_assoc_sup_eq_right_eq_isometric_direct_sums h, sup_assoc_sup_eq_right_eq_isometric_direct_sums h] at this

theorem s_bound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.subInProof n S') : S ≤ S' := by
  refine T.strict ?_
  rw [rel_identity_shift_add_bot_mem hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.rel_eq_zero_of_le (sup_le (h n) (le_sup_right_le_shift_under_scaling _ _))

theorem s_identity_sub_eq_app (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.subInProof φ S = T.subInProof φ S') : S = S' :=
  le_antisymm (s_bound hS hS' fun n => (is_admissible_refl_le _ S).trans (h n).le)
    (s_bound hS' hS fun n => (is_admissible_refl_le _ S').trans (h n).ge)

end ArithmeticProofFramework.StrictSupLeSupRightTheory
