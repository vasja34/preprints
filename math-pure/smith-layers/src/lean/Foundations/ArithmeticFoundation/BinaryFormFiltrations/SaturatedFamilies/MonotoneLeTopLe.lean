-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.PullEqSum

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem sub_le_sub_iff_gt {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPoint (subIntegralFinsetSumMeasureBotUnique x) (subIntegralFinsetSumMeasureBotUnique y) t = subIntegralFinsetSumMeasureBotUnique fun j => geodesicPoint (x j) (y j) t := by
  simp only [to_nn_real_identity_distance_under_scaling _ _ ht, step_identity_exacts_gt, step_identity_sum_identity_gt]

theorem nat_abs_identity_dist_bound (z : M.F) (a : ℝ) (q : ℕ) : subSaturatedFamilies (z.shift a) q = (subSaturatedFamilies z q).shift a := by
  ext1
  funext b
  simp only [L2Filtration.nat_abs_eq_step, step_identity_integrable_on_lim, sub_right_comm]

namespace SaturatedFamily
variable (𝔟 limValueEqZero : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

theorem matrix_identity_monotone_le_top_le_saturated_families (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrixIntegrableOnLim g (z.shift a) q = 𝔟.matrixIntegrableOnLim g z q + a * 𝔟.rank * q := by
  rw [matrixIntegrableOnLim, matrixIntegrableOnLim, nat_abs_identity_dist_bound, L2Filtration.matrix_identity_real, L2Filtration.matrix_identity_eq, FiniteMassSubmoduleSystem.sub_card_eq, 𝔟.mul_identity_pull_eq_fam hg]
  ring

theorem const_eq_matrix_monotone_le_top_le (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrixIntegrableOnLim g z q = conePairing (L2Filtration.ofLatticeElement S) z * q := by
  rw [matrixIntegrableOnLim, const_identity S hg, step_exacts_gt, subSaturatedFamilies, subSaturatedFamilies, matrix_identity_integral_finset_sum_measure_bot_unique, matrix_identity_integral_finset_sum_measure_bot_unique, ← Finset.sum_sub_distrib]
  simp [L2Filtration.matrix_identity_real, matrix_identity z, mul_comm]

theorem step_bound_in_proof_monotone_le_top_le (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.stepIntegrableOnLim g q z a ≤ 𝔟.stepIntegrableOnLim g q z' a :=
  FiniteMassSubmoduleSystem.strict_mono_rank.monotone (inf_le_inf_left _ (sub_top_unique_le fun _ => h _))

theorem matrix_bound_step {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrixIntegrableOnLim g z q ≤ 𝔟.matrixIntegrableOnLim g z' q := by
  rw [← sub_nonneg, matrix_eq_step]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.step_bound_in_proof_monotone_le_top_le q h a)

theorem matrix_bound_monotone_le_top_le (hConstBound : limValueEqZero ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    limValueEqZero.matrixIntegrableOnLim g z' q - limValueEqZero.matrixIntegrableOnLim g z q ≤ 𝔟.matrixIntegrableOnLim g z' q - 𝔟.matrixIntegrableOnLim g z q := by
  rw [matrix_eq_step, matrix_eq_step]
  refine integral_mono (limValueEqZero.integrable_gt_step_integrable_on_lim g q z' z) (𝔟.integrable_gt_step_integrable_on_lim g q z' z) fun a => ?_
  have le := RealValuedLattice.rel_bound_enn_real (inf_le_inf_left (𝔟.supportMemIdeal g q) ((sub_top_unique_le fun _ => h _ :
    (subSaturatedFamilies z q).step a ≤ (subSaturatedFamilies z' q).step a))) (limValueEqZero.supportMemIdeal g q)
  simp only [RealValuedLattice.rel, inf_right_comm _ _ (limValueEqZero.supportMemIdeal g q), inf_eq_right.2 (i_sup_mono_submodule_system_le_pull_eq_fam hConstBound g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem matrix_identity_monotone_le_top_le {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrixIntegrableOnLim g' z q = 𝔟.matrixIntegrableOnLim g z q := by
  have step : ∀ (y : M.F) b, 𝔟.stepIntegrableOnLim g' q y b = 𝔟.stepIntegrableOnLim g q y b := fun y b =>
    𝔟.hg_matrix_eq_pull_eq_sum hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [integrable_eq_step_integrable_on_lim, step]

theorem app_matrix_monotone_le_top_le {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrixIntegrableOnLim g (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) q = 𝔟.matrixIntegrableOnLim g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).stepIntegrableOnLim g q (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) b = 𝔟.stepIntegrableOnLim g q y b := fun y b =>
    𝔟.app_matrix_pull_eq_sum φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = FiniteMassSubmoduleSystem.mapFiltration φ hφ 0 := (L2Filtration.const_identity_l2_filtrations _ _ _ 0).symm
  simp only [integrable_eq_step_integrable_on_lim, zero, step]

theorem pull_eq_step (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).stepIntegrableOnLim (toZeroMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.stepIntegrableOnLim (toZeroMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [stepIntegrableOnLim, pull_eq_sum]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [L2Filtration.step_bound_in_proof (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem pull_eq_matrix (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrixIntegrableOnLim (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixIntegrableOnLim (toZeroMatrix (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrable_gt_step_integrable_on_lim (toZeroMatrix (Λ.up 1 s)) m z 0
  rw [integrable_eq_step_integrable_on_lim, ← RadialMetricAction.value_eq_zero_distance_under_scaling (X := M.F) (Λ.q : ℝ≥0)]
  simp only [pull_eq_step, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.stepIntegrableOnLim (toZeroMatrix (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.stepIntegrableOnLim (toZeroMatrix (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.stepIntegrableOnLim (toZeroMatrix (Λ.up 1 s)) m z a - 𝔟.stepIntegrableOnLim (toZeroMatrix (Λ.up 1 s)) m 0 a,
    ← integrable_eq_step_integrable_on_lim]
  simp

theorem add_identity_monotone_le_top_le {N : FiniteMassSubmoduleSystem.{0} K} {𝔠 : SaturatedFamily N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrixIntegrableOnLim g' z' q = 𝔟.matrixIntegrableOnLim g z q + m * q) :
    𝔠.isIntegralToSubring g' z' = 𝔟.isIntegralToSubring g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_gt_matrix_tendsto hg' z') (((𝔟.tendsto_gt_matrix_tendsto hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem monotone_le_top_le : 𝔟.rank ≤ M.mass := by
  rw [← 𝔟.tendsto_nhds_unique_eq (p := (1, 0)) (by simp)]
  exact FiniteMassSubmoduleSystem.strict_mono_rank.monotone le_top

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
