-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GaussianRealSub
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MeasureExtOfIciEq
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegrableOnIoi

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SubmoduleZModConditionYIdentity
open RadialMetricAction

private theorem integrable_gt_gaussian_real (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem max_identity_step_rank_integrals (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussianPositivePart d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [gaussianPositivePart, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem ioi_eq_pow_y_identity (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussianPositivePart d ϑ + gaussianPositivePart d ϑ) = d ^ 2 := by
  have anti : Antitone (gaussianPositivePart d) := fun ϑ sumSubtypeAddSumSubtype h =>
    integral_mono (IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume (integrable_gt_gaussian_real d) _) (IntegrableConstIsFiniteMeasureTheory.integrable_gt_volume (integrable_gt_gaussian_real d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrable_on_ioi_step_rank_integrals anti (value_nonneg_integrable_on_ioi d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (IntegrableConstIsFiniteMeasureTheory.integrable_eq_ioi (by fun_prop) (integrable_gt_gaussian_real d)
    (by simp only [max_identity_step_rank_integrals]; exact int.add int)).2
  simp only [max_identity_step_rank_integrals, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [CompleteRankLattice L]

theorem max_identity_y_identity (y : L2Filtration L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure y 0 = ∫ a, max (a - ϑ) 0 ∂y.rankMeasure := by
  have e := L2Filtration.measure_identity_l2_filtration 1 0 y y
  rw [L2Filtration.eval_iff_eq_x, L2Filtration.eval_iff_eq_const, ← L2Filtration.const_identity_top_comap_bound_const_data] at e
  rw [e, L2Filtration.rankMeasure, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem gaussian_real_identity_step_rank_integrals {y : L2Filtration L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.rankMeasure = gaussianPositivePart d ϑ) :
    y.rankMeasure = (gaussianReal 0 1).map fun z => d * z := by
  refine IntegrableConstIsFiniteMeasureTheory.measure_ext_of_ici_eq_step_rank_integrals ((L2Filtration.mem_lp_in_proof y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_gt_gaussian_real d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussianPositivePart]

theorem gaussian_real_identity_y_identity (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = gaussianRealReal d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussian_real_eq_zero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem y_identity_step_rank_integrals {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {x y : X} {ξ : ℝ≥0}
    (hn : radius y = ξ * radius x) (hd : dist y x = |(ξ : ℝ) - 1| * radius x) : y = ξ • x := by
  have prod := integrable_on_eq_ioi y x
  have sq := integrable_on_eq_ioi y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [matrix_identity_cat0_geometry, valuation_identity_distance_under_scaling, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end ArithmeticProofFramework.SubmoduleZModConditionYIdentity
