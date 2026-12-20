-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.AntitoneScaling
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralEqZero
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.CardBound
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ScalarColumnImageLeS
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ExistsIsLUB
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
open ToRealLeOfLeOfRealLeInfTheory ClosedSubmoduleSystem

theorem ToRealLeOfLeOfRealLeInfTheory.integrable_gt_max (d β : ℝ) :
    Integrable fun b => gaussianRealReal d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitone_gt_card_bound zero_le_one (sub_le_sub_right h β))
      (antitone_gt_card_bound zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrable_gt_sub_integral_eq_zero d).comp_sub_right β).add steps

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q)
include hQ hf hp hs

theorem norm_identity_mem (b : ℝ) : R.subSubUZero s b ∈ R.T.C ρ := submodule_system_membership_range_gt_rel _ fun i => (R.norm_identity_partition_path hQ hf hp (hs.1 i) _).1.1

theorem norm_identity_le (b : ℝ) : R.subSubUZero s b ≤ R.T.o.pow ρ := submodule_system_sub_le_scalar_column_image_le_s fun i => (R.norm_identity_partition_path hQ hf hp (hs.1 i) _).1

theorem antitone_in_proof_inr_bound_bound : Antitone (R.subSubUZero s) := fun _ _ h =>
  AntitoneIoiTheory.i_sup_mono_le _ fun i => R.antitone_in_proof_antitone_scaling hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem eval_iff_identity_inr_bound_bound {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.subSubUZero (s.evalIff ξ) b = R.subSubUZero s (b / ξ) := by
  refine congrArg (SubmoduleSystem.Sub.isUnitGtElim s.v) (funext fun i => ?_)
  rw [← R.eval_iff_identity_antitone_scaling hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_gt_card_inr_bound_bound {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.normLeN (R.subSubUZero s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.localRank (R.T.pureHull (R.subSubUZero s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.norm_identity_partition_path hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.norm_identity_partition_path hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitone_gt_card_bound (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_gt_max (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_gt_max (s.x i).norm (s.β i)).abs)
  · have h := (sum_bound_scalar_column_image_le_s (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (card_bound_scalar_column_image_le_s (inr_bound_bound (R.norm_identity_mem hQ hf hp hs b)
        (R.norm_identity_le hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((inr_bound_le_sum_scalar_column_image_le_s fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem antitone_gt_inr_bound : Antitone fun b => R.T.pureHull (R.subSubUZero s b) := fun x y h =>
  inr_bound_inclusion (R.norm_identity_mem hQ hf hp hs y) (R.norm_identity_mem hQ hf hp hs x) (R.norm_identity_le hQ hf hp hs x)
    (R.antitone_in_proof_inr_bound_bound hQ hf hp hs h)

theorem integrable_gt_inr_bound :
    Integrable fun b => R.T.localRank (R.T.pureHull (R.subSubUZero s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_gt_card_inr_bound_bound hQ hf hp hs
    (fun x _ h => SubalgebraIsFractionRingCondition.e_nn_real_to_real_mono_le (inr_bound_bound (R.norm_identity_mem hQ hf hp hs x) (R.norm_identity_le hQ hf hp hs x)).1.2.1
      (R.antitone_gt_inr_bound hQ hf hp hs h) zero_le_one) one_pos
    (fun b => inr_bound_bound_scalar_column_image_le_s (R.norm_identity_mem hQ hf hp hs b) (R.norm_identity_le hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_gt_card {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.normLeN (R.subSubUZero s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_gt_card_inr_bound_bound hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (SubalgebraIsFractionRingCondition.e_nn_real_to_real_mono_le (R.norm_identity_le hQ hf hp hs x) (R.antitone_in_proof_inr_bound_bound hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => inr_bound_bound_scalar_column_image_le_s (R.norm_identity_mem hQ hf hp hs b) (R.norm_identity_le hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem submodule_system_membership_inr_bound_bound : SubmoduleSystem.Sub.isUnitGtElim s.v (fun i => R.T.scale (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toLatticeSystem.submodule_system_membership (matrix_mul_apply_scalar_column_image_le_s hs.2) fun i => h_s_tendsto_mem _ (R.f_membership_mem (hs.1 i))

theorem card_bound_inr_bound_bound {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.normLeN (R.subSubUZero s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine card_bound_card_bound_step_rank_integrals (R.submodule_system_membership_inr_bound_bound hs) (R.norm_identity_mem hQ hf hp hs) (R.norm_identity_le hQ hf hp hs)
    (R.antitone_in_proof_inr_bound_bound hQ hf hp hs) (fun b => ?_) hφ (R.integrable_gt_card hQ hf hp hs hφ)
  have mem := fun i b => (R.norm_identity_partition_path hQ hf hp (hs.1 i) b).1.1
  rw [subSubUZero, submodule_system_identity_range_gt_rel _ _ fun i => mem i _]
  refine AntitoneIoiTheory.i_sup_mono_le _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, single_eq_mul _ _ (mem i _)]
  exact (monotone_in_proof _ (R.T.scale_mem_C _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.range_gt_antitone_scaling hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem inr_bound_bound_step_rank_integrals :
    f s ≤ ∫ b, (R.T.localRank (R.T.pureHull (R.subSubUZero s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => inr_bound_bound (R.norm_identity_mem hQ hf hp hs b) (R.norm_identity_le hQ hf hp hs b)
  have mem := fun i b => (R.norm_identity_partition_path hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, integralIdentity⟩ := range_eq_card (fun b => (sat b).1) (R.antitone_gt_inr_bound hQ hf hp hs)
    (R.integrable_gt_inr_bound hQ hf hp hs)
  rw [← R.value s hs, ← integralIdentity]
  refine SubalgebraIsFractionRingCondition.integral_identity_bound hn (R.submodule_system_membership_inr_bound_bound hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.scale_mem_C (s.β i) n sup.1
  have le : (R.U (s.x i)).columnImage (fun j => s.v j i) ≤ R.T.scale (s.β i) n := by
    refine scalar_column_image_le_s (mem i) (R.range_gt_antitone_scaling hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.mvPolynomialEqLam (s.x i) b).columnImage (fun j => s.v j i) ≤ R.T.pureHull (R.subSubUZero s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, subSubUZero] using
        AntitoneIoiTheory.scalar_column_image_bound_support_le_card s.v (fun i' => R.mvPolynomialEqLam (s.x i') (b + s.β i - s.β i')) i
    refine ((monotone_in_proof _ (R.T.map_mem_C _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, single_eq_mul _ _ (sat _).1.1]
    exact (monotone_in_proof _ (R.T.scale_mem_C _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have mvPolynomialPolynomialInrBoundBound := (monotone_in_proof (-s.β i) (R.T.map_mem_C _ _ hU) hn').2 le
  rw [← single_eq_mul _ _ sup.1, neg_add_cancel, s_identity sup.1] at mvPolynomialPolynomialInrBoundBound
  exact (scalar_column_image_identity_scalar_column_image_le_s _ _ hU).ge.trans mvPolynomialPolynomialInrBoundBound
end ClosedSubUZeroData

end ArithmeticProofFramework
