module

public import Borrowing.RankTests
public import Mathlib.Analysis.Convolution

@[expose] public section

/-! A compact approximate identity with explicit support. -/
noncomputable section
namespace Borrowing
open Real Set MeasureTheory Filter Topology
variable {h x : ℝ}

def tent (h x : ℝ) := max (h-|x|) 0
def tentArea (h : ℝ) := ∫ x, tent h x
def tentKernel (h x : ℝ) := tent h x / tentArea h

theorem tent_continuous (h : ℝ) : Continuous (tent h) := by unfold tent; fun_prop

theorem tent_nonneg (h x : ℝ) : 0 ≤ tent h x := le_max_right _ _

theorem tent_zero (hx : h ≤ |x|) : tent h x = 0 := max_eq_right (sub_nonpos.mpr hx)

theorem tent_compact (h : ℝ) : HasCompactSupport (tent h) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-h) (b:=h))
  intro x hx
  exact abs_le.mp (le_of_not_ge (fun h => hx (tent_zero h)))

theorem integrable_tent (h : ℝ) : Integrable (tent h) :=
  (tent_continuous h).integrable_of_hasCompactSupport (tent_compact h)

theorem tent_positive (hh : 0 < h) : 0 < tentArea h :=
  integral_pos_of_integrable_nonneg_ne_zero (tent_continuous h) (integrable_tent h)
    (tent_nonneg h) (x:=0) (by simp [tent,max_eq_left hh.le,hh.ne'])

theorem kernel_nonnegative (hh : 0 < h) (x : ℝ) : 0 ≤ tentKernel h x :=
  div_nonneg (tent_nonneg _ _) (tent_positive hh).le

theorem kernel_off (hx : h ≤ |x|) : tentKernel h x = 0 := by
  rw [tentKernel,tent_zero hx,zero_div]

theorem kernel_continuous (h : ℝ) : Continuous (tentKernel h) :=
  (tent_continuous h).div_const _

theorem kernel_integrable (h : ℝ) : Integrable (tentKernel h) :=
  (integrable_tent h).div_const _

theorem kernel_unit (hh : 0 < h) : (∫ t, tentKernel h t) = 1 := by
  unfold tentKernel
  rw [integral_div]
  exact div_self (tent_positive hh).ne'

theorem kernel_bound (hh : 0 < h) (x : ℝ) :
    |tentKernel h x| ≤ h / tentArea h := by
  rw [abs_of_nonneg (kernel_nonnegative hh _)]
  exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg x]) hh.le) (tent_positive hh).le

theorem kernel_movement (hh : 0 < h) (x y z : ℝ) :
    |tentKernel h (x-y)-tentKernel h (x-z)| ≤ (tentArea h)⁻¹ * |y-z| := by
  have ht := tent_positive hh
  unfold tentKernel tent
  rw [← sub_div,abs_div,abs_of_pos ht,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ ht.le
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

end Borrowing
