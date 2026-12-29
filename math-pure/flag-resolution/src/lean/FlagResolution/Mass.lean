module

public import FlagResolution.Density
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # Calibration integral, gamma value and masses of cells -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set Filter Topology MeasureTheory

def I : ℝ := ∫ x in Ioi 0, g x
def cum (a : ℝ) := ∫ x in (0:ℝ)..a, g x
def mass (a b : ℝ) := cum b - cum a
def remainder (a : ℝ) := I - cum a

theorem formula_g {x : ℝ} (hx : 0 ≤ x) :
    g x = √c₀ * (x ^ (1/2:ℝ) * exp (-(1/4:ℝ)*x^2)) := by
  unfold g curvature φ
  rw [Real.sqrt_mul hx,Real.sqrt_mul c_pos.le,← Real.exp_half,Real.sqrt_eq_rpow x]
  rw [show (-(1/2:ℝ)*x^2)/2 = -(1/4:ℝ)*x^2 by ring]
  ring

theorem g_int : IntegrableOn g (Ioi 0) := by
  have p := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (-1:ℝ) < 1/2)
  apply (p.const_mul (√c₀)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (formula_g (le_of_lt hx)).symm

theorem calibration_eval :
    I = √c₀ * ((1/4:ℝ)^(-(3/4:ℝ)) * (1/2) * Real.Gamma (3/4)) := by
  have e := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
    (by norm_num : (-1:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/4)
  rw [show -((1:ℝ)/2 + 1)/2 = -(3/4) by norm_num,
    show ((1:ℝ)/2 + 1)/2 = 3/4 by norm_num] at e
  rw [I,← e,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [formula_g (le_of_lt hx),Real.rpow_two]

theorem calibration_pos : 0 < I := by
  rw [calibration_eval]
  have := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/4)
  have := c_pos
  positivity

theorem calibration_square : I ^ 2 = 2 * Real.Gamma (3/4)^2 / √(2*π) := by
  have u : ((1/4:ℝ)^(-(3/4:ℝ))) ^ 2 = 8 := by
    rw [← Real.rpow_two,← Real.rpow_mul (by norm_num)]
    rw [show -(3/4:ℝ)*2 = (1/2)*(-3) by norm_num,Real.rpow_mul (by norm_num),
      ← Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num)]
    norm_num [Real.rpow_neg,show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num]
  rw [calibration_eval,mul_pow,Real.sq_sqrt c_pos.le,mul_pow,mul_pow,u,c₀]
  ring

theorem cum_deriv (x : ℝ) : HasDerivAt cum (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (g_cont.intervalIntegrable 0 x)
    (g_cont.stronglyMeasurableAtFilter _ _) g_cont.continuousAt

@[fun_prop] theorem cum_cont : Continuous cum := continuous_iff_continuousAt.mpr
  fun x => (cum_deriv x).continuousAt

theorem cum_zero : cum 0 = 0 := by simp [cum]

theorem cum_limit : Tendsto cum atTop (𝓝 I) :=
  intervalIntegral_tendsto_integral_Ioi 0 g_int (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)

theorem rem_limit : Tendsto remainder atTop (𝓝 0) := by
  simpa only [sub_self] using! cum_limit.const_sub I

theorem cum_mono : Monotone cum :=
  monotone_of_deriv_nonneg (fun x => (cum_deriv x).differentiableAt)
    fun x => by rw [(cum_deriv x).deriv]; exact g_nn _

theorem cum_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : cum a < cum b := by
  have p : StrictMonoOn cum (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) cum_cont.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(cum_deriv _).deriv]
    exact g_pos hx
  exact p ha (ha.trans hab.le) hab

theorem remainder_pos {a : ℝ} (ha : 0 ≤ a) : 0 < remainder a :=
  sub_pos.mpr ((cum_strict ha (by linarith : a < a+1)).trans_le (cum_mono.ge_of_tendsto cum_limit _))

theorem mass_eq (a b : ℝ) : mass a b = ∫ x in a..b, g x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cum_deriv x)
    (g_cont.intervalIntegrable a b)).symm

theorem mass_nn {a b : ℝ} (h : a ≤ b) : 0 ≤ mass a b := sub_nonneg.mpr (cum_mono h)

theorem mass_pos {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : 0 < mass a b :=
  sub_pos.mpr (cum_strict ha h)

end FlagResolution
