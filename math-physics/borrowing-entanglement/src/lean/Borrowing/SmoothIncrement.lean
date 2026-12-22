module

public import Borrowing.PhaseTests

@[expose] public section

/-! A first-order expansion of bounded probes, uniform even for a moving branch. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {a b u h x C : ℝ} {f g : ℝ → ℝ}

theorem smooth_clip (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (ha : 0 ≤ a)
    (hh : 0 ≤ h) :
    a*b*(h-(clip b (-log a+h)-clip b (-log a))) ≤ 2*a*h^2 + 48*h/n := by
  have hp : 0 < b := by linarith
  have hd := (clip_stretch b (-log a) hh).1
  by_cases hy : b/2 ≤ h
  · linarith only [mul_le_mul_of_nonneg_right hy (mul_nonneg ha hh),
      mul_nonneg (mul_nonneg ha hp.le) hd,show (0:ℝ) ≤ 48*h/n by positivity]
  by_cases hz : -log a ≤ b^2+b/2
  · simp only [clip, min_eq_left (by linarith : -log a+h ≤ b^2+b),
      min_eq_left (by linarith : -log a ≤ b^2+b),add_sub_cancel_left,sub_self,mul_zero]
    positivity
  have hu := tiny_mass hb hn hl ha (lt_of_not_ge hz)
  have hm : a*b ≤ 48/n := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ b) (by decide : 1 ≤ 3)) ha).trans'
    (le_of_eq (by rw [pow_one])) |>.trans hu
  rw [div_eq_mul_inv] at hm ⊢
  linarith only [mul_nonneg (mul_nonneg ha hp.le) hd,mul_le_mul_of_nonneg_right hm hh,
    mul_nonneg ha (sq_nonneg h)]

theorem slope_comparison (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (ha : 0 ≤ a) (hh : 0 ≤ h) :
    b*a*|b^2*(phase b (-log a+h)-phase b (-log a))-π*h| ≤
    8*a*h^2+192*h/n+16*a*h := by
  have hp : 0 < b := by linarith
  have hc : 0 ≤ π-coefficient b := by
    unfold coefficient
    linarith only [rate_pi hb,mul_pos hp (rate_pos hb)]
  have he := sub_nonneg.mpr (clip_stretch b (-log a) hh).2
  rw [phase_sub,← mul_assoc,← coefficient,abs_of_nonpos]
  · have hu := smooth_clip hb hn hl ha hh
    rw [div_eq_mul_inv] at hu ⊢
    linarith only [mul_le_mul_of_nonneg_left (coefficient_loss hb) (mul_nonneg ha hh),
      hu,mul_le_mul_of_nonneg_right (coefficient_bound hb)
        (mul_nonneg (mul_nonneg ha hp.le) he)]
  · linarith only [mul_nonneg hc hh,mul_nonneg (coefficient_pos hb).le he]

theorem phase_square (hb : 4 ≤ b) (hh : 0 ≤ h) (x : ℝ) :
    b*b^2*(phase b (x+h)-phase b x)^2 ≤ 16*h^2 := by
  have hp : 0 < b := by linarith
  have he := phase_lipschitz hb x (x+h)
  rw [add_sub_cancel_left,abs_of_nonneg hh] at he
  have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at ht
  have hc := pow_le_pow_left₀ (coefficient_pos hb).le (coefficient_bound hb) 2
  unfold coefficient at hc
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ b^4 by positivity),
    mul_le_mul_of_nonneg_right hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right (show b*b^2 ≤ b^4 by
      linarith only [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ b) (show 0 ≤ b^3 by positivity)])
        (sq_nonneg (phase b (x+h)-phase b x))]


theorem smooth_increment (hf : PhaseProbe f g C) (hb : 4 ≤ b) (hn : 0 < n)
    (hl : b^2 = log n) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    b*a*|b^2*(f (phase b (-log a+h))-f (phase b (-log a))) - π*h*g (phase b (-log a))| ≤
    C*(24*a*h^2+192*h/n+16*a*h) := by
  let y := phase b (-log a+h)
  let z := phase b (-log a)
  have hp : 0 < b := by linarith
  have hc : 0 ≤ C := zero_le_one.trans hf.large
  have h1 := mul_le_mul_of_nonneg_left (hf.quadratic z y) (show 0 ≤ b*a*b^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (phase_square hb hh (-log a)) (mul_nonneg hc ha)
  have h3 := mul_le_mul (slope_comparison hb hn hl ha hh) (hf.slope z) (abs_nonneg _) (by positivity)
  change b*a*|b^2*(f y-f z)-π*h*g z| ≤ _
  rw [show b^2*(f y-f z)-π*h*g z = b^2*(f y-f z-(y-z)*g z) + (b^2*(y-z)-π*h)*g z by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hp.le ha)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [h1,h2,h3]

end Borrowing
