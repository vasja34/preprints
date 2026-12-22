-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SMembership
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GaussianRealSub
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MatrixZMod
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
open ClosedSubmoduleSystem SubmoduleSystem.Sub

variable {T : ClosedSubmoduleSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem submodule_system_sub_mem : T.o ∈ T.C Unit := SubmoduleSystem.Sub.n_identity T.o ▸ h_ss_identity_mem

omit [Fintype ρ] in
theorem matrix_mul_apply_scalar_column_image_le_s [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : GaussianRealCondition v) : ValuationSubringFintyCondition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem scalar_column_image_identity_scalar_column_image_le_s (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.scale t (U.columnImage v) = (T.scale t U).columnImage v := map_matrix_eq_units t _ hU

theorem inr_bound_inclusion (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.pureHull S ≤ T.pureHull S' :=
  pure_hull_le hS (inr_bound_bound hS' ho).1 (le.trans (inr_bound_bound hS' ho).2.1)

theorem inr_bound_eq_s_scalar_column_image_le_s (h : T.IsPure S) : T.pureHull S = S := le_antisymm (pure_hull_le h.1 h le_rfl) (inr_bound_bound h.1 h.2.1).2.1

theorem inr_bound_bound_scalar_column_image_le_s (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.normLeN S φ / φ ≤ T.localRank (T.pureHull S) := by
  obtain ⟨pure, le, -⟩ := inr_bound_bound hS ho
  rw [div_le_iff₀' hφ, ← (mul_identity_direct_sum_submodules pure.1 pure.2.1).1 pure φ hφ.le]
  exact SubalgebraIsFractionRingCondition.e_nn_real_to_real_mono_le pure.2.1 le hφ.le

theorem card_bound_scalar_column_image_le_s (ho : S ≤ T.o.pow ρ) : T.localRank S ≤ Fintype.card ρ :=
  (SubalgebraIsFractionRingCondition.e_nn_real_to_real_mono_le le_rfl ho zero_le_one).trans_eq is_pure_pow_and_rank.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.IsPure (U i))
include hU

theorem submodule_system_sub_le_scalar_column_image_le_s : isUnitGtElim v U ≤ T.o.pow ρ := AntitoneIoiTheory.sup_le_le v fun i => (hU i).2.1.trans (SubmoduleSystem.Sub.n_identity _).le

theorem inr_bound_le_sum_scalar_column_image_le_s : T.localRank (T.pureHull (isUnitGtElim v U)) ≤ ∑ i, T.localRank (U i) := by
  have h := AntitoneIoiTheory.inr_bound_le_sum v hU (fun _ => sub_eq_zero_direct_sum_submodules.1) fun _ => bot_le
  have e : isUnitGtElim v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((AntitoneIoiTheory.sup_le_le v fun _ => le_rfl).trans SubmoduleSystem.Sub.sub_eq_bot_exacts.le)
  simpa only [e, inr_bound_eq_s_scalar_column_image_le_s sub_eq_zero_direct_sum_submodules.1, sub_eq_zero_direct_sum_submodules.2, sub_zero] using h

theorem sum_bound_scalar_column_image_le_s [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.localRank (U (c j)) ≤ T.normLeN (isUnitGtElim v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.localRank (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using card_bound_scalar_column_image_le_s (hU i).2.1))
  have subInProof : T.rel (T.o.pow ρ) (T.subInProof φ (isUnitGtElim v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.localRank (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← matrix_identity_tagged_functional_realization]
    refine (AntitoneIoiTheory.rel_bound_antitone_ioi_theory T.toMeasuredSubmoduleSystem 1 _ (V := fun j => T.subInProof φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [ClosedSubmoduleSystem.subInProof, univ_identity_sup_identity_eq φ submodule_system_sub_mem, SubmoduleSystem.Sub.n_identity]
      refine (SubmoduleSystem.Sub.sub_direct_sum_submodules _ _ _).trans_le (sup_le_sup ?_ (AntitoneIoiTheory.scalar_column_image_bound _ _))
      simpa only [hc, Matrix.one_apply, columnImage] using AntitoneIoiTheory.scalar_column_image_bound_support_le_card v U (c j)
    · have h := is_pure_pow_and_rank.1.rel_le_enn_real_direct_sum_submodules (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, is_pure_pow_and_rank.2, SubmoduleSystem.Sub.n_identity, Fintype.card_unit, Nat.cast_one] at h
  have split := SubalgebraIsFractionRingCondition.rel_scale_add (submodule_system_sub_le_scalar_column_image_le_s (v := v) hU) φ
  rw [SubalgebraIsFractionRingCondition.rel_scale_eq_card_mul hφ.le, ← SubalgebraIsFractionRingCondition.e_nn_real_identity_matrix_z_mod (submodule_system_sub_le_scalar_column_image_le_s hU) hφ.le] at split
  have real := split.le.trans (add_le_add subInProof le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (SubalgebraIsFractionRingCondition.value_nonneg_det_gt_from_blocks _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (SubalgebraIsFractionRingCondition.value_nonneg_det_gt_from_blocks _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem scalar_column_image_le_s {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.scale (-b) ((A b).columnImage w) ≤ S) : U.columnImage w ≤ S := by
  refine comap_submodule_iff.2 ((h.2.2 _ (T.inf_comap_mem_C _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (comap_submodule_iff.1 ((scalar_column_image_identity_scalar_column_image_le_s (-b) w (hA b)).ge.trans (le b)))

end ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
