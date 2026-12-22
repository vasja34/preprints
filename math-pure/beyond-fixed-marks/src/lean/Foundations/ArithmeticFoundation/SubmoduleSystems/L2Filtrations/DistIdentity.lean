-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.StrictMonoGtStep
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]

theorem integrable_gt_gaussian_real (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (mem_lp_gt_measure x y).integrable_mul (mem_lp_gt_measure_l2_filtrations x y)

theorem integral_identity_dist_identity (x : L2Filtration L) : mixedMoment x x = ∫ a, a ^ 2 ∂x.rankMeasure := by
  rw [mixedMoment, measure_identity_l2_filtrations, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem measure_identity_dist_identity (x y : L2Filtration L) : mixedMoment x x = ∫ p, p.1 ^ 2 ∂jointRankMeasure x y := by
  rw [integral_identity_dist_identity, ← map_fst_joint_rank_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem measure_identity_mixed_moment (x y : L2Filtration L) : mixedMoment y y = ∫ p, p.2 ^ 2 ∂jointRankMeasure x y := by
  rw [integral_identity_dist_identity, ← map_snd_joint_rank_measure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem measure_eq_add_dist_identity (x y : L2Filtration L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂jointRankMeasure x y = α * mixedMoment x x + β * mixedMoment y y + γ * mixedMoment x y := by
  have h₁ := (mem_lp_gt_measure x y).integrable_sq.const_mul α
  have h₂ := (mem_lp_gt_measure_l2_filtrations x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (jointRankMeasure x y) := h₁.add h₂
  rw [integral_add h₃ ((integrable_gt_gaussian_real x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← measure_identity_dist_identity, ← measure_identity_mixed_moment, ← mixedMoment]

theorem dist_eq_add_dist_identity (x y : L2Filtration L) : dist x y ^ 2 = mixedMoment x x + mixedMoment y y - 2 * mixedMoment x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂jointRankMeasure x y := by
        rw [dist_sq_eq_integral_sq_sub]; congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment y y - 2 * mixedMoment x y := by rw [measure_eq_add_dist_identity]; ring

theorem eval_iff_eq_mul_l2_filtrations (s t : ℝ≥0) (x y : L2Filtration L) : mixedMoment (dilate s x) (dilate t y) = s * t * mixedMoment x y := by
  rw [mixedMoment, measure_identity_l2_filtration, integral_map (by fun_prop) (by fun_prop), mixedMoment, ← integral_const_mul]
  congr 1; ext p; ring

theorem eval_iff_eq_x (x : L2Filtration L) : dilate 1 x = x := by ext a; simp [z_mod_eq_cone]

theorem eval_iff_eq_const (x : L2Filtration L) : dilate 0 x = const 0 := by ext a; simp [z_mod_eq_cone]

theorem eval_iff_eq_mul_dist_identity (t : ℝ≥0) (x y : L2Filtration L) : mixedMoment x (dilate t y) = t * mixedMoment x y := by
  simpa [eval_iff_eq_x] using eval_iff_eq_mul_l2_filtrations 1 t x y

theorem const_eq_zero_dist_identity (x : L2Filtration L) : mixedMoment x (const 0) = 0 := by
  simpa [eval_iff_eq_const] using eval_iff_eq_mul_dist_identity 0 x x

theorem dist_identity_l2_filtration (x : L2Filtration L) : dist x (const 0) ^ 2 = mixedMoment x x := by
  rw [dist_eq_add_dist_identity, const_eq_zero_dist_identity, const_eq_zero_dist_identity]; ring

theorem add_identity_mixed_moment (x y : L2Filtration L) : mixedMoment (convolution x y) (convolution x y) = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := by
  calc mixedMoment (convolution x y) (convolution x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂jointRankMeasure x y := by
        rw [integral_identity_dist_identity, add_identity_mul_mem_of_real, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := by rw [measure_eq_add_dist_identity]; ring

theorem add_identity_dist_identity (x y : L2Filtration L) : mixedMoment x (convolution x y) = mixedMoment x x + mixedMoment x y := by
  calc mixedMoment x (convolution x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂jointRankMeasure x y := by
        rw [mixedMoment, eval_iff_eq_measure, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment x y := by rw [measure_eq_add_dist_identity]; ring

theorem icc_have_i : IsCompleteCAT0 (L2Filtration L) := by
  have := complete_space (L := L)
  refine IsCompleteCAT0.priority_normed_add_comm_group dense_finite_range fun x hx y hy => ⟨dilate (1 / 2) (convolution x y), fun z _ => ?_⟩
  have hIntegralMap := measure_integrable_bound z hx hy
  rw [dist_eq_add_dist_identity, dist_eq_add_dist_identity, dist_eq_add_dist_identity, dist_eq_add_dist_identity, eval_iff_eq_mul_l2_filtrations, eval_iff_eq_mul_dist_identity, add_identity_mixed_moment]
  push_cast
  linarith

theorem eval_iff_identity_add_identity (s t : ℝ≥0) (x : L2Filtration L) : dilate (s * t) x = dilate s (dilate t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, eval_iff_eq_const, eval_iff_eq_const]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, eval_iff_eq_const, eval_iff_eq_step hs, const_eq_bot, const_eq_bot]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [eval_iff_eq_step (mul_ne_zero hs ht), eval_iff_eq_step hs, eval_iff_eq_step ht, NNReal.coe_mul, div_div]

theorem dist_identity_top_comap_bound_const_data (t : ℝ≥0) (x y : L2Filtration L) : dist (dilate t x) (dilate t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_eq_add_dist_identity, dist_eq_add_dist_identity, eval_iff_eq_mul_l2_filtrations, eval_iff_eq_mul_l2_filtrations, eval_iff_eq_mul_l2_filtrations]
  ring

theorem dist_identity_top_comap_bound_const_data_l2_filtrations (s t : ℝ≥0) (x : L2Filtration L) :
    dist (dilate s x) (dilate t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_identity_l2_filtration, dist_eq_add_dist_identity, eval_iff_eq_mul_l2_filtrations,
    eval_iff_eq_mul_l2_filtrations, eval_iff_eq_mul_l2_filtrations]
  ring

theorem dist_identity_l2_filtrations (x y : L2Filtration L) : dist x (dilate (1 / 2) (convolution x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_eq_add_dist_identity, dist_eq_add_dist_identity, eval_iff_eq_mul_l2_filtrations, eval_iff_eq_mul_dist_identity,
    add_identity_mixed_moment, add_identity_dist_identity]
  push_cast
  ring

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
