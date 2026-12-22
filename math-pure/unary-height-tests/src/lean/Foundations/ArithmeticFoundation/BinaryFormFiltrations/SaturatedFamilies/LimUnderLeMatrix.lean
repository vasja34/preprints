-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.StepConst
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.MatrixBound
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.BotValBotGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section PadicValIntPureTheory
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 limValueEqZero : SaturatedFamily M) (c c' : SaturatedFiltration M)
include hg
variable [Infinite K]
omit hg in
theorem SaturatedFiltration.tendsto_gt_matrix_saturated_filtration :
    Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s)) (c'.fiber (homogeneousCoords s))) cofinite (𝓝 (c.limUnderCofinite c')) :=
  c.matrix_lim_under_eq_eq c' ▸ c.tendsto_gt_matrix_mono_monotone_top_val_eq_data c'
omit hg in
theorem SaturatedFiltration.matrix_bound_lim_under_le_matrix {p : K × K} (hp : p ≠ 0) : c.limUnderCofinite c' ≤ conePairing (c.fiber p) (c'.fiber p) := by
  rw [c.matrix_lim_under_eq_eq, ← one_mul (c.valEq c')]
  exact (one_mul_gt hp).mul_le_matrix_mono_monotone_top_val_eq_data (fun _ => rfl) fun _ => rfl
omit hg in
theorem SaturatedFiltration.pow_identity_lim_under_le_matrix {p : K × K} (hp : p ≠ 0) : c.limUnderCofinite c = radius (c.fiber p) ^ 2 := by
  rw [c.matrix_lim_under_eq_eq, ← one_mul (c.valEq c)]
  exact (one_mul_gt hp).mul_eq_pow_mono_monotone_top_val_eq_data fun _ => rfl
theorem SaturatedFiltration.mul_le_matrix_lim_under_le_matrix (q : ℕ) : q * c.limUnderCofinite c' ≤ conePairing (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q) :=
  c.matrix_lim_under_eq_eq c' ▸ (const_identity_mul_identity_gt hg q).mul_le_matrix_mono_monotone_top_val_eq_data (fun _ => rfl) fun _ => rfl
theorem SaturatedFiltration.pow_eq_mul_lim_under_le_matrix (q : ℕ) : radius (c.supportMemIdeal g hg q) ^ 2 = q * c.limUnderCofinite c :=
  c.matrix_lim_under_eq_eq c ▸ ((const_identity_mul_identity_gt hg q).mul_eq_pow_mono_monotone_top_val_eq_data fun _ => rfl).symm
private theorem SaturatedFiltration.mul_identity_lim_under_le_matrix (q : ℕ) : radius (c.supportMemIdeal g hg q) = √q * √(c.limUnderCofinite c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.pow_eq_mul_lim_under_le_matrix hg, Real.sqrt_sq (value_nonneg _)]
private theorem SaturatedFiltration.dist_le_mul_lim_under_le_matrix (q : ℕ) : dist (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q) ≤ √q * c.matrixStep c' := by
  rw [SaturatedFiltration.matrixStep, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [integrable_on_eq_ioi, c.pow_eq_mul_lim_under_le_matrix hg, c'.pow_eq_mul_lim_under_le_matrix hg]
  linarith [SaturatedFiltration.mul_le_matrix_lim_under_le_matrix hg c c' q]
omit hg in
theorem SaturatedFiltration.tendsto_gt_matrix_lim_under_le_matrix (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r) := c.tendsto_gt_matrix_step_const z
theorem SaturatedFiltration.add_bound_lim_under_le_matrix (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z' (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) :
    c.isIntegralToSubring g z + r ≤ c.isIntegralToSubring g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (rangeStepStepConst.a_le_b_bot_val_bot_gt (rangeStepStepConst.tendsto_gt_at_top_integral_le_real r) (c.tendsto_gt_at_top_bot_val_bot_gt hg z _) fun q => ?_)
  have := matrix_bound (c.supportMemIdeal g hg q) (subSaturatedFamilies z q) (subIntegralFinsetSumMeasureBotUnique fun _ => z')
  rw [SaturatedFiltration.botValBotGt, dist_dist_identity_gt, matrix_identity, matrix_identity (subSaturatedFamilies z q)]
  linarith [c.mul_le_matrix_step_const hg hr q]

theorem SaturatedFiltration.matrix_bound_is_integral_to_subring (z : M.F) : c.isIntegralToSubring g z ≤ conePairing z (c.fiber (onePointMatrix g)) := by
  have hp : onePointMatrix g ≠ 0 := fun h => hg (by
    rw [onePointMatrix, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (SaturatedFamily.const S).isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement ((SaturatedFamily.const S).fiber (onePointMatrix g))) z := fun S => by
    rw [SaturatedFamily.const_eq_matrix_pull_eq_mul hg, SaturatedFamily.const_eq_s]
  have bot : conePairing (L2Filtration.ofLatticeElement ((SaturatedFamily.const ⊥).fiber (onePointMatrix g))) z = 0 := by rw [SaturatedFamily.const_eq_s, L2Filtration.of_lattice_element_bot, matrix_eq_zero_distance_under_scaling]
  rw [c.integral_congr_ae_filter_upwards_eq (by rw [SaturatedFamily.const_eq_matrix_pull_eq_mul hg, L2Filtration.top_identity_deg_identity_top_identity_gt]), matrix_identity,
    (one_mul_gt hp).matrix_identity_mono_monotone_top_val_eq_data (c := c) (fun _ => rfl)]
  exact c.integral_mono_top_le ((const _).trans bot) bot (const _) fun a => (c.step a).matrix_bound_is_integral_to_subring hg z
theorem SaturatedFiltration.sub_le_dist_lim_under_le_matrix (z z' : M.F) :
    (c.isIntegralToSubring g z - c.isIntegralToSubring g z') - (c'.isIntegralToSubring g z - c'.isIntegralToSubring g z') ≤ dist z z' * c.matrixStep c' := by
  refine rangeStepStepConst.a_le_b_bot_val_bot_gt (u := fun q => c.botValBotGt hg z' z q - c'.botValBotGt hg z' z q) ?_ (rangeStepStepConst.tendsto_gt_at_top_integral_le_real _) fun q => ?_
  · simpa only [sub_div] using (c.tendsto_gt_at_top_bot_val_bot_gt hg z' z).sub (c'.tendsto_gt_at_top_bot_val_bot_gt hg z' z)
  have := (matrix_le_dist_cat0_geometry (subSaturatedFamilies z q) (subSaturatedFamilies z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (SaturatedFiltration.dist_le_mul_lim_under_le_matrix hg c c' q) dist_nonneg)
  rw [dist_identity_integrable_on_lim, rangeStepStepConst.mul_identity_bot_val_bot_gt] at this
  rw [SaturatedFiltration.botValBotGt, SaturatedFiltration.botValBotGt]
  linarith
theorem SaturatedFiltration.sub_le_dist (z z' : M.F) : c.isIntegralToSubring g z - c.isIntegralToSubring g z' ≤ dist z z' * √(c.limUnderCofinite c) := by
  refine rangeStepStepConst.a_le_b_bot_val_bot_gt (c.tendsto_gt_at_top_bot_val_bot_gt hg z' z) (rangeStepStepConst.tendsto_gt_at_top_integral_le_real _) fun q => ?_
  rw [SaturatedFiltration.botValBotGt, matrix_identity, matrix_identity (subSaturatedFamilies z' q), ← rangeStepStepConst.mul_identity_bot_val_bot_gt, ← dist_identity_integrable_on_lim, ← c.mul_identity_lim_under_le_matrix hg, mul_comm]
  exact matrix_le_dist _ _ _

theorem SaturatedFiltration.le_of_tendsto_of_tendsto_const_mul : IsGeodesicallyConcave (c.isIntegralToSubring g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendsto_gt_matrix_pull_eq_mul hg z).const_mul _).add ((c.tendsto_gt_matrix_pull_eq_mul hg z').const_mul _))
    (c.tendsto_gt_matrix_pull_eq_mul hg _) fun q => ?_
  have := matrix_in_proof_distance_under_scaling (c.supportMemIdeal g hg q) (subSaturatedFamilies z q) (subSaturatedFamilies z' q) t ht
  simp only [← mul_div_assoc, ← add_div, hp_step_eq z z' q ht, matrix_identity _ (c.supportMemIdeal g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem SaturatedFiltration.matrix_le_gam (z z' : M.F) :
    c.limUnderCofinite c' - √(dist z z' ^ 2 + c.limUnderCofinite c - 2 * (c.isIntegralToSubring g z' - c.isIntegralToSubring g z)) * √(c'.limUnderCofinite c') ≤
      c'.isIntegralToSubring g z' - c'.isIntegralToSubring g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendsto_gt_at_top_bot_val_bot_gt hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendsto_gt_at_top_bot_val_bot_gt hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have mvPolynomialEqLam := rangeStepStepConst.matrix_bound_bot_val_bot_gt (subSaturatedFamilies z q) (subSaturatedFamilies z' q) (c.supportMemIdeal g hg q) (c'.supportMemIdeal g hg q)
  have root : dist (subSaturatedFamilies z q) (subSaturatedFamilies z' q) ^ 2 + radius (c.supportMemIdeal g hg q) ^ 2 - 2 * c.botValBotGt hg z z' q =
      q * (dist z z' ^ 2 + c.limUnderCofinite c - 2 * (c.botValBotGt hg z z' q / q)) := by
    rw [dist_identity_pull_eq_mul, c.pow_eq_mul_lim_under_le_matrix hg]
    field_simp
  rw [← SaturatedFiltration.botValBotGt, ← SaturatedFiltration.botValBotGt, root, Real.sqrt_mul pos.le, c'.mul_identity_lim_under_le_matrix hg, rangeStepStepConst.mul_identity_bot_val_bot_gt] at mvPolynomialEqLam
  rw [le_div_iff₀' pos]
  linarith [SaturatedFiltration.mul_le_matrix_lim_under_le_matrix hg c c' q]


theorem SaturatedFamily.sub_le_matrix (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) (z : M.F) :
    𝔟.isIntegralToSubring g z - limValueEqZero.isIntegralToSubring g z ≤ radius z * √(𝔟.rank + limValueEqZero.rank - 2 * (𝔟.degreeOfLeN limValueEqZero).rank) := by
  refine rangeStepStepConst.a_le_b_bot_val_bot_gt (u := fun q => 𝔟.matrixIntegrableOnLim g z q - limValueEqZero.matrixIntegrableOnLim g z q) ?_ (rangeStepStepConst.tendsto_gt_at_top_integral_le_real _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendsto_gt_matrix_tendsto hg z).sub (limValueEqZero.tendsto_gt_matrix_tendsto hg z)
  have is_open_mem_target : dist (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (L2Filtration.ofLatticeElement (limValueEqZero.supportMemIdeal g q)) ≤ √q * √(𝔟.rank + limValueEqZero.rank - 2 * (𝔟.degreeOfLeN limValueEqZero).rank) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [integrable_on_eq_ioi, L2Filtration.pow_identity_matrix_identity, L2Filtration.pow_identity_matrix_identity, L2Filtration.matrix_identity_of_lattice_element, (const_identity_mul_identity_gt hg q).val_eq,
      (const_identity_mul_identity_gt hg q).val_eq]
    linarith [(const_identity_mul_identity_gt hg q).le_inf_inf_le_left_le_sat_tendsto_at_top_ci_sup 𝔟 limValueEqZero]
  have := (matrix_le_dist_cat0_geometry (subSaturatedFamilies z q) (subSaturatedFamilies 0 q) _ _).trans (mul_le_mul_of_nonneg_left is_open_mem_target dist_nonneg)
  rw [dist_identity_integrable_on_lim, rangeStepStepConst.mul_identity_bot_val_bot_gt] at this
  rw [SaturatedFamily.matrixIntegrableOnLim, SaturatedFamily.matrixIntegrableOnLim, radius]
  linarith
theorem lim_under_le_matrix (c : SaturatedFiltration M) (z : M.F) (R : ℕ) (hz : IsIntegerStepWithin z R) :
    limUnder cofinite (fun s : K => conePairing z (c.fiber (s, 1))) ≤ c.matrixLimUnder g z R ∧
      c.matrixLimUnder g z R ≤ conePairing z (c.fiber (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.tendsto_gt_matrix_lim_under_le_matrix z
  have zero : c.isIntegralToSubring g 0 = 0 := by simp [SaturatedFiltration.isIntegralToSubring, SaturatedFamily.is_constructible_mem_as_ideal hg, L2Filtration.value_eq_zero_matrix_identity]
  rw [← c.nat_abs_inl_bound_eq hg hz, (tendsto_gt_cofinite_mono_monotone_top_val_eq_data (F := fun p => conePairing z (c.fiber p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, x_identity] using c.add_bound_lim_under_le_matrix hg 0 z hr, c.matrix_bound_is_integral_to_subring hg z⟩
end PadicValIntPureTheory
end BinaryForms
end ArithmeticProofFramework
