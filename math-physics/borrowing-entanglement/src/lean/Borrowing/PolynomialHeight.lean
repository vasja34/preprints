module

public import Borrowing.Information

@[expose] public section

/-! A polynomial profile in log mass. Its cumulative count has a well-conditioned inverse. -/
noncomputable section
namespace Borrowing
open Real Finset

def width (k : ℕ) : ℝ := 4*k
def curve (k : ℕ) (L : ℝ) := 1 / (width k * (L + width k))
def height (k : ℕ) (L x : ℝ) := 1 + curve k L * x * (L-x)
def census (k : ℕ) (L x : ℝ) := exp x * height k L x ^ (2*k)
variable {k n : ℕ} {L x y : ℝ}

theorem width_ge (k : ℕ) [NeZero k] : 4 ≤ width k := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  unfold width
  linarith

theorem width_pos (k : ℕ) [NeZero k] : 0 < width k := by linarith [width_ge k]

theorem curve_pos (k : ℕ) [NeZero k] (hL : 0 ≤ L) : 0 < curve k L := by
  have := width_pos k
  unfold curve
  positivity

theorem curve_scale (k : ℕ) [NeZero k] (hL : 0 ≤ L) :
    curve k L * width k * (L+width k) = 1 := by
  have := width_pos k
  unfold curve
  field_simp

theorem curve_shallow (k : ℕ) [NeZero k] (hL : 0 ≤ L) :
    curve k L * (1+L) ≤ 1 := by
  have hc := curve_pos k hL
  have hw := width_ge k
  have hd : 1+L ≤ width k * (L+width k) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hd hc.le,curve_scale k hL]

theorem height_base (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L) :
    1 ≤ height k L x := by
  have := curve_pos k (hx.trans hx')
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hx'))

theorem height_change (k : ℕ) [NeZero k] (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ L) :
    width k * |height k L x-height k L y| ≤ y-x := by
  have hc := curve_pos k (hx.trans (h.trans hy))
  have hw := width_pos k
  have he : width k * (height k L x-height k L y) =
      width k * curve k L * (y-x) * (x+y-L) := by unfold height; ring
  rw [← abs_of_pos hw,← abs_mul,he]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ width k * curve k L * (y-x) by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h))]
  have ht : |x+y-L| ≤ L+width k := abs_le.mpr ⟨by linarith,by linarith⟩
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity) (sub_nonneg.mpr h))).trans
  linarith only [congrArg (fun t : ℝ => t*(y-x)) (curve_scale k (hx.trans (h.trans hy)))]

theorem height_left (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L) :
    height k L x ≤ 1+x := by
  have hc := curve_pos k (hx.trans hx')
  have hs := curve_shallow k (hx.trans hx')
  unfold height
  linarith only [mul_le_mul_of_nonneg_right hs hx,mul_nonneg hc.le (sq_nonneg x),mul_nonneg hc.le hx]

theorem height_right (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L) :
    height k L x ≤ 1+(L-x) := by
  have h := height_left k (sub_nonneg.mpr hx') (show L-x ≤ L by linarith)
  rw [height,sub_sub_cancel] at h
  unfold height
  linarith only [h]

theorem height_curve (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L) :
    curve k L * height k L x ≤ 1 :=
  (mul_le_mul_of_nonneg_left ((height_left k hx hx').trans (by linarith : 1+x ≤ 1+L))
    (curve_pos k (hx.trans hx')).le).trans (curve_shallow k (hx.trans hx'))

theorem census_ends (k : ℕ) (L : ℝ) : census k L 0 = 1 ∧ census k L L = exp L := by
  simp [census,height]

theorem census_positive (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L) :
    0 < census k L x :=
  mul_pos (exp_pos _) (pow_pos (zero_lt_one.trans_le (height_base k hx hx')) _)

end Borrowing
