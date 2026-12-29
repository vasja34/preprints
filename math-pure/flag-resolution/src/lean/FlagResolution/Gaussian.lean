module

public import FlagResolution.Refine
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Normal density and strict decay of successive interval masses -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set MeasureTheory Filter Topology

def c₀ := (Real.sqrt (2 * Real.pi))⁻¹
def φ (x : ℝ) := c₀ * exp (-(1/2:ℝ) * x^2)
def Q (a : ℝ) := ∫ x in Ioi a, φ x

theorem c_pos : 0 < c₀ := by unfold c₀; positivity
theorem phi_pos (x : ℝ) : 0 < φ x := mul_pos c_pos (exp_pos _)
theorem phi_neg (x : ℝ) : φ (-x) = φ x := by simp [φ]
theorem phi_integrable : Integrable φ volume :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul c₀

theorem phi_deriv (x : ℝ) : HasDerivAt φ (-(x*φ x)) x := by
  have e := (((hasDerivAt_id' x).pow 2).const_mul (-(1/2:ℝ))).exp.const_mul c₀
  convert e using 1
  · rfl
  simp only [φ,Pi.pow_apply]
  ring

@[fun_prop] theorem phi_cont : Continuous φ := continuous_iff_continuousAt.mpr
  fun x => (phi_deriv x).continuousAt

theorem phi_less {x y : ℝ} (h : 0 ≤ x) (u : x < y) : φ y < φ x := by
  unfold φ
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by nlinarith)) c_pos

theorem gaussian_half : Q 0 = 1/2 := by
  rw [Q]
  unfold φ c₀
  rw [integral_const_mul,integral_gaussian_Ioi,show π / (1/2) = 2*π by ring]
  field_simp

theorem interval_phi (a b : ℝ) : Q a - Q b = ∫ x in a..b, φ x :=
  intervalIntegral.integral_Ioi_sub_Ioi' phi_integrable.integrableOn phi_integrable.integrableOn

theorem gaussian_neg (x : ℝ) : Q (-x) = 1 - Q x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) φ
  simp only [phi_neg,neg_zero,← interval_phi,gaussian_half] at h
  linarith

theorem gaussian_deriv (x : ℝ) : HasDerivAt Q (-φ x) x := by
  have z : Q = fun y => Q 0 - ∫ t in (0:ℝ)..y, φ t := by
    ext y
    rw [← interval_phi]
    ring
  have u := intervalIntegral.integral_hasDerivAt_right
    (phi_cont.intervalIntegrable 0 x) (phi_cont.stronglyMeasurableAtFilter _ _) phi_cont.continuousAt
  rw [z]
  exact u.const_sub _

@[fun_prop] theorem gaussian_cont : Continuous Q := continuous_iff_continuousAt.mpr
  fun x => (gaussian_deriv x).continuousAt

theorem gaussian_strict : StrictAnti Q :=
  strictAnti_of_deriv_neg (fun x => by rw [(gaussian_deriv x).deriv]; exact neg_neg_of_pos (phi_pos _))

theorem gaussian_nn (x : ℝ) : 0 ≤ Q x := integral_nonneg fun _ => (phi_pos _).le

theorem gaussian_pos (x : ℝ) : 0 < Q x :=
  (gaussian_nn (x+1)).trans_lt (gaussian_strict (by linarith))

theorem gaussian_zero : Tendsto Q atTop (𝓝 0) := by
  have t := intervalIntegral_tendsto_integral_Ioi 0 phi_integrable.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  change Tendsto (fun b => ∫ t in (0:ℝ)..b, φ t) atTop (𝓝 (Q 0)) at t
  simp_rw [← interval_phi] at t
  simpa only [sub_sub_cancel,sub_self] using t.const_sub (Q 0)

theorem diff_strict {a b h : ℝ} (a0 : 0 ≤ a) (ab : a < b) (hp : 0 < h) :
    Q b - Q (b+h) < Q a - Q (a+h) := by
  have e : StrictAntiOn (fun x => Q x - Q (x+h)) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0) (by fun_prop)
    intro x hx
    have y := (gaussian_deriv x).sub ((gaussian_deriv (x+h)).comp x ((hasDerivAt_id' x).add_const h))
    rw [Function.comp_def] at y
    change deriv (Q - fun x => Q (x+h)) x < 0
    rw [y.deriv]
    have l := phi_less (show 0 ≤ x from interior_subset hx) (by linarith : x < x+h)
    linarith
  exact e a0 (a0.trans ab.le) ab

end FlagResolution
