-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepGt
import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.CeilSubIntCastStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
theorem IsL2Filtration.low_int {L : Type*} [CompleteRankLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsL2Filtration f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := L2Filtration.integrable_on_gt_ioi anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section
variable {J : Type} [Fintype J]
theorem iff_equiv_identity (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (piSubspace A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  FiniteMassSubmoduleSystem.iff_i_inf_le_of_finite.trans (forall_congr' fun j => SubmoduleSystem.Sub.comap_submodule_iff_order_on_submodules (f := fun _ : Unit => j))
theorem sum_identity_finite_mass_submodule_system (A : J → M.Sub Unit) : FiniteMassSubmoduleSystem.rank (piSubspace A) = ∑ j, FiniteMassSubmoduleSystem.rank (A j) := by
  have e : piSubspace A = (SubmoduleSystem.Sub.pi A).comap (selImpl K (Equiv.uniqueProd J Unit)) := SubmoduleSystem.Sub.ext fun x => by
    rw [iff_equiv_identity, SubmoduleSystem.Sub.comap_submodule_iff_order_on_submodules, SubmoduleSystem.Sub.submodule_system_iff]
    rfl
  rw [e, FiniteMassSubmoduleSystem.comap_submodule_sel, FiniteMassSubmoduleSystem.submodule_system_eq_sum]
theorem submodule_system_sub_gt (A B : J → M.Sub Unit) : piSubspace A ⊓ piSubspace B = piSubspace fun j => A j ⊓ B j := SubmoduleSystem.Sub.ext fun x =>
  ((and_congr (iff_equiv_identity A x) (iff_equiv_identity B x)).trans forall_and.symm).trans (iff_equiv_identity (fun j => A j ⊓ B j) x).symm
theorem sub_top_unique_le {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : piSubspace A ≤ piSubspace B :=
  fun x hx => (iff_equiv_identity B x).2 fun j => h j ((iff_equiv_identity A x).1 hx j)
theorem sub_eq_top : piSubspace (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (iff_equiv_identity _ x).2 fun _ => trivial
theorem sub_eq_bot_integral_finset_sum_measure_bot_unique : piSubspace (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((iff_equiv_identity _ x).1 hx j) ()
theorem step_gt_integral_finset_sum_measure_bot_unique (x : J → M.F) : IsL2Filtration fun a => piSubspace fun j => (x j).step a :=
  L2Filtration.step_gt_step_rank_integrals (f := piSubspace) (fun _ _ => sub_top_unique_le) sub_eq_top sub_eq_bot_integral_finset_sum_measure_bot_unique
    (fun U V _ => by simp only [FiniteMassSubmoduleSystem.sub_card_eq, sum_identity_finite_mass_submodule_system, Finset.sum_sub_distrib, le_refl]) x
def subIntegralFinsetSumMeasureBotUnique (x : J → M.F) : L2Filtration (M.Sub J) := (step_gt_integral_finset_sum_measure_bot_unique x).toL2Filtration
private theorem step_identity_pi_subspace (x : J → M.F) (a : ℝ) : (subIntegralFinsetSumMeasureBotUnique x).step a = piSubspace fun j => (x j).step a := rfl
private theorem sum_identity_saturated_families (x y : J → M.F) : L2Filtration.jointRankMeasure (subIntegralFinsetSumMeasureBotUnique x) (subIntegralFinsetSumMeasureBotUnique y) = ∑ j, L2Filtration.jointRankMeasure (x j) (y j) :=
  L2Filtration.measure_identity _ _ fun a b => by
    rw [step_identity_pi_subspace, step_identity_pi_subspace, submodule_system_sub_gt, FiniteMassSubmoduleSystem.sub_card_eq, sum_identity_finite_mass_submodule_system, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => L2Filtration.joint_rank_measure_ici_prod_ici (x j) (y j) a b
private theorem sum_identity_integral_finset_sum_measure_bot_unique (x : J → M.F) : (subIntegralFinsetSumMeasureBotUnique x).firstMoment = ∑ j, (x j).firstMoment := by
  simp only [fun j => L2Filtration.measure_identity_first_moment (x j) (x j), L2Filtration.measure_identity_first_moment (subIntegralFinsetSumMeasureBotUnique x) (subIntegralFinsetSumMeasureBotUnique x), sum_identity_saturated_families]
  exact integral_finsetSum_measure fun j _ => L2Filtration.integrable_gt_prod_identity _ _
theorem matrix_identity_integral_finset_sum_measure_bot_unique (x y : J → M.F) : conePairing (subIntegralFinsetSumMeasureBotUnique x) (subIntegralFinsetSumMeasureBotUnique y) = ∑ j, conePairing (x j) (y j) := by
  simp only [L2Filtration.low_identity, sum_identity_saturated_families]
  exact integral_finsetSum_measure fun j _ => L2Filtration.integrable_gt_measure_bounded_step_filtrations _ _
theorem step_identity_sum_identity_gt (x y : J → M.F) : subIntegralFinsetSumMeasureBotUnique x ⊞₂ subIntegralFinsetSumMeasureBotUnique y = subIntegralFinsetSumMeasureBotUnique fun j => x j ⊞₂ y j := by
  refine L2Filtration.z_identity_sq_eq_sq_value_nonneg_le (fun a b => ?_) ?_
  · rw [step_identity_pi_subspace, step_identity_pi_subspace, submodule_system_sub_gt]
    exact sub_top_unique_le fun j => L2Filtration.step_bound_in_proof_sq_eq_sq_value_nonneg_le _ _ a b
  · simp only [sum_identity_integral_finset_sum_measure_bot_unique, L2Filtration.add_identity, Finset.sum_add_distrib, le_refl]
theorem step_identity_exacts_gt (c : ℝ≥0) (x : J → M.F) : c • subIntegralFinsetSumMeasureBotUnique x = subIntegralFinsetSumMeasureBotUnique fun j => c • x j := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [step_identity_pi_subspace, L2Filtration.arithmetic_action_left_mul_matrix, L2Filtration.z_mod_eq_cone, L2Filtration.const_eq_bot]
  split_ifs
  exacts [sub_eq_top.symm, sub_eq_bot_integral_finset_sum_measure_bot_unique.symm, rfl]
end

private theorem IsIntegerStepWithin.computable_gt_range {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : z.LowStepFtopData R := CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.exists_computable_effective_case h.1 h.2.1 h.2.2
private theorem low_neg_le_neg_integral_finset_sum_measure_bot_unique {z : M.F} {R : ℕ} (h : CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep z) {r : ℝ} (hr : z.LowStepFtopData r) (le : r ≤ R) :
    IsIntegerStepWithin z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem step_identity_integral_finset_sum_measure_bot_unique (R : ℕ) (z : M.F) (a : ℝ) : (roundedTruncation R z).step a = (z.truncate R).step (⌈a⌉ : ℤ) := by
  simp only [roundedTruncation, L2Filtration.inl_bound_eq_step, sub_zero, div_one, one_mul, zero_add]
theorem range_step_identity (R : ℕ) (z : M.F) : IsIntegerStepWithin (roundedTruncation R z) R := by
  have range := L2Filtration.low_ite_eq_left z R
  refine ⟨fun a => by rw [step_identity_integral_finset_sum_measure_bot_unique, step_identity_integral_finset_sum_measure_bot_unique, Int.ceil_intCast], ?_, ?_⟩ <;> rw [step_identity_integral_finset_sum_measure_bot_unique]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem IsIntegerStepWithin.z_identity {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : roundedTruncation R z = z :=
  L2Filtration.ext (funext fun a => by rw [step_identity_integral_finset_sum_measure_bot_unique, L2Filtration.LowStepFtopData.lam_identity_low_step_ftop_data_mono (R := R) h.computable_gt_range, ← h.1 a])
theorem IsIntegerStepWithin.mono {z : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (hR : R ≤ R') : IsIntegerStepWithin z R' :=
  low_neg_le_neg_integral_finset_sum_measure_bot_unique h.1 h.computable_gt_range (Nat.cast_le.2 hR)
theorem IsIntegerStepWithin.aeval_iff : IsIntegerStepWithin (0 : M.F) 0 :=
  ⟨CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.aeval_iff, L2Filtration.const_eq_top_comp_step (by simp), L2Filtration.const_eq_bot_comp_step (by simp)⟩
theorem IsIntegerStepWithin.box {z z' : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (h' : IsIntegerStepWithin z' R') : IsIntegerStepWithin (z ⊞₂ z') (R + R') :=
  low_neg_le_neg_integral_finset_sum_measure_bot_unique (CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.box h.1 h'.1) (CeilAddLeCeilSubIntCastTheory.sum_const_ceil_sub_int_cast_step h.computable_gt_range h'.computable_gt_range) (Nat.cast_add R R').ge
theorem IsIntegerStepWithin.step_eq_icc {z z' : M.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (h' : IsIntegerStepWithin z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.step_eq_icc h.1 h'.1, Int.ceil_intCast]
theorem IsIntegerStepWithin.smul {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (n : ℕ) : IsIntegerStepWithin ((n : ℝ≥0) • z) (n * R) :=
  low_neg_le_neg_integral_finset_sum_measure_bot_unique (CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.smul h.1 n) (h.computable_gt_range.smul n) (by simp)
theorem IsIntegerStepWithin.nat_abs_in_proof {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (q : ℤ) : IsIntegerStepWithin (z.shift q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.nat_abs_in_proof h.1 q, h.computable_gt_range.low _ ?_, h.computable_gt_range.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem IsIntegerStepWithin.add_eq_range {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    z.firstMoment + R * M.mass = ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.add_eq_range h.1 h.computable_gt_range
theorem IsIntegerStepWithin.pow_eq_finrank {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    radius z ^ 2 = R ^ 2 * M.mass + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.pow_eq_finrank h.1 h.computable_gt_range
theorem IsIntegerStepWithin.matrix_eq_range_integral_finset_sum_measure_bot_unique {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (S : M.Sub Unit) :
    conePairing (L2Filtration.ofLatticeElement S) z + R * FiniteMassSubmoduleSystem.rank S = ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step (R - i)) :=
  CeilAddLeCeilSubIntCastTheory.StepConditionCeilSubIntCastStep.matrix_eq_range_integral_finset_sum_measure_bot_unique h.1 h.computable_gt_range S

end BinaryForms
end ArithmeticProofFramework
