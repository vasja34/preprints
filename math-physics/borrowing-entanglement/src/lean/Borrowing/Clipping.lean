module

public import Borrowing.Increment

@[expose] public section

/-! Each information value past the margin pays for its own cutoff error. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {a b h : ℝ} {n : ℕ}

theorem tiny_mass (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (ha : 0 ≤ a)
    (hx : b^2 + b/2 < -log a) : a*b^3 ≤ 48/n := by
  have hp : 0 < b := by linarith
  have hn' : (0:ℝ) < n := by positivity
  rcases ha.eq_or_lt with h0|h0
  · rw [← h0,zero_mul]; positivity
  have hy : b/2 ≤ -log (a*n) := by
    rw [log_mul h0.ne' hn'.ne']
    linarith
  have h := (pow_div_factorial_le_exp _ (show 0 ≤ b/2 by positivity) 3).trans (exp_le_exp.mpr hy)
  rw [exp_neg,exp_log (by positivity),← one_div,div_le_div_iff₀ (by positivity) (by positivity)] at h
  norm_num [Nat.factorial] at h
  rw [le_div_iff₀ hn']
  linarith only [h]

theorem clip_loss (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (ha : 0 ≤ a)
    (hx : 0 ≤ -log a) (hh : 0 ≤ h) :
    a*(4*b*(h-(clip b (-log a+h)-clip b (-log a)))*secant b (-log a)^2) ≤
      8*a*h^2*secant b (-log a)^2 + 192*h/n := by
  have hp : 0 < b := by linarith
  have hd := (clip_stretch b (-log a) hh).1
  have hs := secant_pos hb hx
  by_cases hy : b/2 ≤ h
  · have hc : b*(h-(clip b (-log a+h)-clip b (-log a))) ≤ 2*h^2 := by
      linarith only [mul_nonneg hp.le hd,mul_le_mul_of_nonneg_right hy hh]
    linarith only [mul_le_mul_of_nonneg_right hc
      (show 0 ≤ a*secant b (-log a)^2 by positivity),show (0:ℝ) ≤ 192*h/n by positivity]
  by_cases hz : -log a ≤ b^2+b/2
  · simp only [clip, min_eq_left (by linarith : -log a+h ≤ b^2+b),
      min_eq_left (by linarith : -log a ≤ b^2+b),add_sub_cancel_left,sub_self,mul_zero,zero_mul]
    positivity
  have hu := tiny_mass hb hn hl ha (lt_of_not_ge hz)
  have hv := pow_le_pow_left₀ hs.le (secant_bounds hb hx).2 2
  rw [div_eq_mul_inv] at hu ⊢
  linarith only [mul_nonneg hd (show 0 ≤ a*b*secant b (-log a)^2 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ a*b*h by positivity),mul_le_mul_of_nonneg_right hu hh,
    show 0 ≤ a*h^2*secant b (-log a)^2 by positivity]

theorem weighted_increment (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (ha : 0 ≤ a) (hx : 0 ≤ -log a) (hh : 0 ≤ h) :
    b*a*|b^2*(test b (-log a+h)-test b (-log a))-coefficient b*h*secant b (-log a)^2| ≤
      56*a*h^2*secant b (-log a)^2 + 192*h/n := by
  have h1 := mul_le_mul_of_nonneg_left (test_increment hb hx hh) ha
  linarith only [h1,clip_loss hb hn hl ha hx hh]

end Borrowing
