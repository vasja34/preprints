-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GaussianRealSub
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegrableOnIoi
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RealEqIntegral

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace ArithmeticProofFramework

private theorem integrable_gt_gaussian_real (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integrable_gt_max_pow_eq_measure (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((integrable_gt_gaussian_real d).sub (integrable_const ϑ)).sup (integrable_const 0)

theorem mul_identity_lim_const_add_le {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : gaussianPositivePart d (d * ϑ) = d * gaussianPositivePart 1 ϑ := by
  simp only [gaussianPositivePart, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]

theorem ioi_identity_integral_eq_zero {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), gaussianPositivePart d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), gaussianPositivePart 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [gaussianPositivePart, le_of_lt hr]]
    simp
  · have := integral_comp_mul_left_Ioi (gaussianPositivePart d) 0 hd
    simp only [mul_identity_lim_const_add_le hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']

theorem tendsto_gt_at_top_integral_eq_zero (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => gaussianPositivePart (ξ * d) (ξ * β - φ) - gaussianPositivePart (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * gaussianRealReal d β)) := by
  have hm : MeasurableSet {z : ℝ | β ≤ d * z} := measurableSet_le measurable_const (by fun_prop)
  simp only [gaussianPositivePart, ← integral_sub (integrable_gt_max_pow_eq_measure _ _) (integrable_gt_max_pow_eq_measure _ _)]
  rw [gaussianRealReal, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((integrable_gt_max_pow_eq_measure _ _).sub (integrable_gt_max_pow_eq_measure _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ * d * z - (ξ * β - φ) - (ξ * d * z - ξ * β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : β ≤ d * z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]

theorem integrable_const_le (β : ℝ) : gaussianRealReal 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [gaussianRealReal, h]

theorem integrable_gt_sub_integral_eq_zero (d : ℝ) : Integrable fun b => gaussianRealReal d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_gt_real (by fun_prop) (integrable_gt_gaussian_real d)

theorem integral_eq_zero_step_rank_integrals (d : ℝ) : ∫ b, (gaussianRealReal d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (real_eq_integral (by fun_prop) (integrable_gt_gaussian_real d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end ArithmeticProofFramework
