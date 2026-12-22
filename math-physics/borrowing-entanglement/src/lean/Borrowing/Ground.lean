module

public import Borrowing.CommonMass

@[expose] public section

/-! Ordinary rank density of the limiting Dirichlet sine on the unit interval. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Set Filter Topology
variable {x y : ℝ}

def ground (x : ℝ) := (Icc (0:ℝ) 1).indicator (fun t => √2*sin (π*t)) x
def groundDensity := (Icc (0:ℝ) 1).indicator density

theorem ground_nonneg (x : ℝ) : 0 ≤ ground x := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [ground,indicator_of_mem hx]
    exact mul_nonneg (sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1)
      (mul_le_of_le_one_right pi_pos.le hx.2))
  rw [ground,indicator_of_notMem hx]

theorem ground_measurable : Measurable ground :=
  (measurable_const.mul (continuous_sin.measurable.comp
    (measurable_const.mul measurable_id))).indicator measurableSet_Icc

theorem ground_sq (x : ℝ) : ground x ^ 2 = groundDensity x := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [ground,groundDensity,indicator_of_mem hx,indicator_of_mem hx,mul_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; rfl
  rw [ground,groundDensity,indicator_of_notMem hx,indicator_of_notMem hx]
  norm_num

theorem ground_integrable : Integrable groundDensity :=
  (continuous_density.integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem ground_total : (∫ x, groundDensity x) = 1 := by
  rw [groundDensity,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact total_density

theorem ground_test (f : ℝ → ℝ) :
    (∫ x, groundDensity x*f x) = integralLaw f := by
  simp only [groundDensity,← indicator_mul_left]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rfl

theorem density_change (x y : ℝ) : |density x-density y| ≤ 16*|x-y| := by
  rw [density,density,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    sq_sub_sq,abs_mul]
  have h := abs_sin_sub_sin_le (π*x) (π*y)
  rw [← mul_sub,abs_mul,abs_of_pos pi_pos] at h
  have hg := (abs_add_le _ _).trans (add_le_add (abs_sin_le_one (π*x)) (abs_sin_le_one (π*y)))
  linarith only [mul_le_mul_of_nonneg_right hg (abs_nonneg (sin (π*x)-sin (π*y))),h,
    mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg (x-y))]

def constrain (x : ℝ) := max (-max (-x) (-1)) 0

theorem constrain_lip (x y : ℝ) : |constrain x-constrain y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [neg_sub_neg]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [neg_sub_neg]

theorem ground_value (x : ℝ) : groundDensity x = density (constrain x) := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [groundDensity,indicator_of_notMem (fun h : x ∈ Icc (0:ℝ) 1 => hx.not_ge h.1),constrain,
      max_eq_left (by linarith : -1 ≤ -x),neg_neg,max_eq_right hx.le]
    simp [density]
  rcases le_or_gt x 1 with hy|hy
  · rw [groundDensity,indicator_of_mem (show x ∈ Icc (0:ℝ) 1 from ⟨hx,hy⟩),constrain,
      max_eq_left (by linarith : -1 ≤ -x),neg_neg,max_eq_left hx]
  rw [groundDensity,indicator_of_notMem (fun h : x ∈ Icc (0:ℝ) 1 => hy.not_ge h.2),constrain,
    max_eq_right (by linarith : -x ≤ -1),neg_neg,max_eq_left zero_le_one]
  simp [density]


theorem ground_shift {t : ℝ} (ht : |t| ≤ 1) :
    shiftVariation groundDensity t ≤ 48*|t| := by
  let I := Icc (-1:ℝ) 2
  have he : ∀ x, |groundDensity x-groundDensity (x-t)| ≤ I.indicator (fun _ => 16*|t|) x := by
    intro x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx,ground_value,ground_value]
      apply (density_change _ _).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [sub_sub_cancel] using constrain_lip x (x-t)
    have h1 : x ∉ Icc (0:ℝ) 1 := fun hv => hx ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have h2 : x-t ∉ Icc (0:ℝ) 1 := fun hv => hx ⟨by linarith [hv.1,(abs_le.mp ht).1],
      by linarith [hv.2,(abs_le.mp ht).2]⟩
    rw [groundDensity,indicator_of_notMem h1,indicator_of_notMem h2,indicator_of_notMem hx,
      sub_zero,abs_zero]
  have hi : Integrable (I.indicator (fun _ => 16*|t|)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const
  apply (integral_mono (ground_integrable.sub (ground_integrable.comp_sub_right t)).abs hi he).trans
  rw [integral_indicator_const _ measurableSet_Icc,volume_real_Icc,max_eq_left (by norm_num),
    smul_eq_mul]
  exact le_of_eq (by ring)

end Borrowing
