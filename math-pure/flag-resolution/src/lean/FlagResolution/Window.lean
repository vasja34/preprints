module

public import FlagResolution.Conditional
public import FlagResolution.DensityPeak
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The active interval of radii and the area of the quadratic envelope -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set MeasureTheory Filter Topology

@[fun_prop] theorem tent_cont : Continuous tent := by unfold tent; fun_prop

def kernel (v u : ℝ) := (v-u)*tent u
@[fun_prop] theorem kernel_cont (v : ℝ) : Continuous (kernel v) := by unfold kernel; fun_prop

theorem half_area : (∫ x in (0:ℝ)..2, tent x) = 1/3 := by
  let f := fun x : ℝ => -(2-x)^3/24
  have t (x : ℝ) (h : x ∈ uIcc (0:ℝ) 2) : HasDerivAt f (tent x) x := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at h
    have k := ((((hasDerivAt_id' x).const_sub 2).pow 3).neg).div_const 24
    rw [tent,abs_of_nonneg h.1,max_eq_left (sub_nonneg.mpr h.2)]
    convert k using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt t (tent_cont.intervalIntegrable _ _)]
  norm_num [f]

theorem area (v : ℝ) : (∫ x in (-2:ℝ)..2, kernel v x) = 2*v/3 := by
  have t (x y : ℝ) : IntervalIntegrable (kernel v) volume x y := (kernel_cont v).intervalIntegrable x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (t (-2) 0) (t 0 2)]
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := 2) (kernel v)
  rw [neg_zero] at e
  rw [← e,← intervalIntegral.integral_add
    ((show Continuous (fun x => kernel v (-x)) from (kernel_cont v).comp continuous_neg).intervalIntegrable _ _) (t 0 2)]
  have id (x : ℝ) : kernel v (-x)+kernel v x = 2*v*tent x := by
    unfold kernel
    rw [tent_symm]
    ring
  simp_rw [id,intervalIntegral.integral_const_mul,half_area]
  ring

def lo (m : ℕ) (s : ℝ) := m*s/(m+2)
def hi (m : ℕ) (s : ℝ) := m*s/(m-2)
def speed (m : ℕ) (s r : ℝ) := m*s/r^2

variable {m : ℕ} {s : ℝ} (hm : 2 < (m:ℝ)) (hs : 0 < s)

include hm hs in
theorem endpoints : 0 < lo m s ∧ lo m s ≤ hi m s ∧
    shift m s (lo m s) = 2 ∧ shift m s (hi m s) = -2 := by
  have p : (0:ℝ) < m := by linarith
  have t : (0:ℝ) < m-2 := by linarith
  unfold lo hi shift
  refine ⟨by positivity,div_le_div_of_nonneg_left (by positivity) t (by linarith),?_,?_⟩
  all_goals field_simp; ring

include hm in
theorem active {r : ℝ} (hr : 0 < r) (on : |shift m s r| < 2) :
    0 < s ∧ r ∈ Ioc (lo m s) (hi m s) := by
  have p : (0:ℝ) < m := by linarith
  have t : (0:ℝ) < m-2 := by linarith
  obtain ⟨l,u⟩ := abs_lt.mp on
  unfold shift at l u
  field_simp at l u
  have x : 0 < (m:ℝ)*s := by nlinarith
  exact ⟨pos_of_mul_pos_right x p.le,
    (div_lt_iff₀ (by positivity : (0:ℝ) < m+2)).mpr (by linarith),
    (le_div_iff₀ t).mpr (by linarith)⟩

include hm hs in
theorem window {r : ℝ} (u : r ∈ Icc (lo m s) (hi m s)) : |shift m s r| ≤ 2 := by
  have p : (0:ℝ) < m := by linarith
  have hr := (endpoints hm hs).1.trans_le u.1
  have l := (div_le_iff₀ (by positivity : (0:ℝ) < m+2)).mp u.1
  have r := (le_div_iff₀ (by linarith : (0:ℝ) < m-2)).mp u.2
  apply abs_le.mpr
  unfold shift
  constructor <;> field_simp <;> linarith

end FlagResolution.Phase
