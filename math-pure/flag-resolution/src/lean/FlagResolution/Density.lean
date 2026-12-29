module

public import FlagResolution.Gaussian

/-! # Square root of the second derivative and Gaussian tail integrals -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set Filter Topology MeasureTheory

def curvature (x : ℝ) := x*φ x
def g (x : ℝ) := Real.sqrt (curvature x)

@[fun_prop] theorem curvature_cont : Continuous curvature := by unfold curvature; fun_prop
@[fun_prop] theorem g_cont : Continuous g := curvature_cont.sqrt
theorem curv_pos {x : ℝ} (h : 0 < x) : 0 < curvature x := mul_pos h (phi_pos _)
theorem curv_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ curvature x := mul_nonneg h (phi_pos _).le
theorem g_pos {x : ℝ} (h : 0 < x) : 0 < g x := Real.sqrt_pos.mpr (curv_pos h)
theorem g_nn (x : ℝ) : 0 ≤ g x := Real.sqrt_nonneg _
theorem g_sq {x : ℝ} (h : 0 ≤ x) : g x ^ 2 = curvature x := Real.sq_sqrt (curv_nn h)

theorem curv_deriv (x : ℝ) : HasDerivAt curvature (φ x - x^2*φ x) x := by
  have e := (hasDerivAt_id' x).mul (phi_deriv x)
  convert e using 1
  · rfl
  ring

theorem exp_bound (x : ℝ) (h : 2 ≤ x) : φ x ≤ c₀ * exp (-x) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) c_pos.le

theorem phi_zero : Tendsto φ atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c₀
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun x => (phi_pos x).le
  · exact (eventually_ge_atTop _).mono fun x hx => exp_bound x hx

theorem curv_zero : Tendsto curvature atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul c₀
  simp only [mul_zero,pow_one] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact (eventually_ge_atTop 0).mono fun _ h => curv_nn h
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    rw [curvature,mul_left_comm c₀]
    exact mul_le_mul_of_nonneg_left (exp_bound x hx) (by linarith)

theorem curv_interval (a b : ℝ) : (∫ x in a..b, curvature x) = φ a - φ b := by
  have d (x : ℝ) : HasDerivAt (fun t => -φ t) (curvature x) x := by
    have h := (phi_deriv x).neg
    rw [neg_neg] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (curvature_cont.intervalIntegrable a b)]
  ring

def primitive (a x : ℝ) := -Q x - (x-a)*φ x
def wing (a x : ℝ) := (x-a)*curvature x

theorem primitive_deriv (a x : ℝ) : HasDerivAt (primitive a) (wing a x) x := by
  have d := (gaussian_deriv x).neg.sub (((hasDerivAt_id' x).sub_const a).mul (phi_deriv x))
  convert d using 1
  · rfl
  unfold wing curvature
  ring

theorem primitive_limit (a : ℝ) : Tendsto (primitive a) atTop (𝓝 0) := by
  have lim := gaussian_zero.neg.sub (curv_zero.sub (phi_zero.const_mul a))
  rw [neg_zero,mul_zero,sub_zero,sub_zero] at lim
  apply lim.congr'
  filter_upwards with x
  simp [primitive,curvature,sub_mul]

theorem wing_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Ioi a) : 0 ≤ wing a x :=
  mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (curv_nn (ha.trans (le_of_lt hx)))

theorem wing_int {a : ℝ} (ha : 0 ≤ a) : IntegrableOn (wing a) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => primitive_deriv a x)
    (fun _ => wing_nonneg ha) (primitive_limit a)

theorem wing_tail {a : ℝ} (ha : 0 ≤ a) : (∫ x in Ioi a, wing a x) = Q a := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => primitive_deriv a x)
    (fun _ => wing_nonneg ha) (primitive_limit a)]
  simp [primitive]

end FlagResolution
