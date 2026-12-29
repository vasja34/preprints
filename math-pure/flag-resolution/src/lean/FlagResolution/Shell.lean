module

public import FlagResolution.Window

/-! # Substitution from radius to signed distance at a fixed threshold sum -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set MeasureTheory

def shell (m : ℕ) (s r : ℝ) := kernel m (shift m s r) * speed m s r

variable {m : ℕ} {s : ℝ} (hm : 2 < (m:ℝ)) (hs : 0 < s)

theorem derivative {r : ℝ} (p : 0 < r) (m : ℕ) (s : ℝ) :
    HasDerivAt (shift m s) (-speed m s r) r := by
  have d := ((((hasDerivAt_const r s).div (hasDerivAt_id' r) p.ne').sub_const 1).const_mul (m:ℝ))
  convert d using 1
  · rfl
  unfold speed
  ring

include hm hs

theorem positive_section (x : ℝ) (h : x ∈ uIcc (lo m s) (hi m s)) : 0 < x := by
  rw [uIcc_of_le (endpoints hm hs).2.1] at h
  exact (endpoints hm hs).1.trans_le h.1

theorem speed_cont : ContinuousOn (speed m s) (uIcc (lo m s) (hi m s)) := by
  unfold speed
  exact continuousOn_const.div (continuousOn_id.pow _) fun x hx =>
    (sq_pos_of_pos (positive_section hm hs x hx)).ne'

theorem shift_cont : ContinuousOn (shift m s) (uIcc (lo m s) (hi m s)) :=
  fun x hx => (derivative (positive_section hm hs x hx) m s).continuousAt.continuousWithinAt

theorem shell_int : IntervalIntegrable (shell m s) volume (lo m s) (hi m s) :=
  (((kernel_cont _).comp_continuousOn (shift_cont hm hs)).mul (speed_cont hm hs)).intervalIntegrable

theorem change_var :
    (∫ r in lo m s..hi m s, shell m s r) = 2*(m:ℝ)/3 := by
  have l := intervalIntegral.integral_comp_mul_deriv
    (f' := fun x => -speed m s x) (fun x hx => derivative (positive_section hm hs x hx) m s)
    (speed_cont hm hs).neg (kernel_cont m)
  obtain ⟨_,_,a,b⟩ := endpoints hm hs
  simp only [a,b,Function.comp_def,mul_neg,intervalIntegral.integral_neg] at l
  rw [intervalIntegral.integral_symm (-2) 2,area] at l
  exact neg_injective l

theorem majorize {r : ℝ} (v : r ∈ Icc (lo m s) (hi m s)) :
    radialWeight r * tent (shift m s r) ≤ peak / ((m:ℝ)^2 - 4) * shell m s r := by
  have p := (endpoints hm hs).1.trans_le v.1
  have l : (0:ℝ) < m^2 - 4 := by nlinarith
  have e : r*speed m s r = m + shift m s r := by
    unfold speed shift
    field_simp
    ring
  have u := weight_peak r p.le
  have k : (m:ℝ)^2-4 ≤ ((m:ℝ)-shift m s r)*(r*speed m s r) := by
    have z := sq_le_sq.mpr (by simpa using window hm hs v : |shift m s r| ≤ |(2:ℝ)|)
    rw [e]
    nlinarith
  have g := mul_le_mul_of_nonneg_left k peak_pos.le
  have y := mul_le_mul_of_nonneg_right u l.le
  apply le_of_mul_le_mul_right _ (mul_pos l p)
  unfold shell kernel
  field_simp
  apply le_of_mul_le_mul_right _ p
  unfold logWeight at y
  linarith only [mul_le_mul_of_nonneg_right (y.trans g) (tent_nn (shift m s r))]

theorem truncated :
    (∫ r in lo m s..hi m s, radialWeight r * tent (shift m s r)) ≤
      peak / ((m:ℝ)^2-4) * (2*m/3) := by
  rw [← change_var hm hs,← intervalIntegral.integral_const_mul]
  have l : ContinuousOn (fun r => radialWeight r * tent (shift m s r))
      (uIcc (lo m s) (hi m s)) :=
    weight_cont.continuousOn.mul (tent_cont.comp_continuousOn (shift_cont hm hs))
  exact intervalIntegral.integral_mono_on (endpoints hm hs).2.1 l.intervalIntegrable
    ((shell_int hm hs).const_mul _) fun _ => majorize hm hs

end FlagResolution.Phase
