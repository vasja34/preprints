module

public import Borrowing.Brackets
public import Borrowing.Moments

@[expose] public section

/-! Uniform error bounds for one selected fraction. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {a p q b t E W H c K k : ℝ}

def prediction (W c H : ℝ) := W^2 - 2*W*c*H

theorem prediction_bounds (hW : 0 ≤ W) (hc : |c| ≤ 1) (hH : 0 ≤ H) :
    W^2 - 2*W*H ≤ prediction W c H ∧ prediction W c H ≤ W^2 + 2*W*H := by
  unfold prediction
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (mul_nonneg hW hH)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (mul_nonneg hW hH)
  constructor <;> linarith

theorem weighted_shift (ha : 0 < a) (hW : 0 ≤ wave a t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (h : p/4 ≤ b) :
    |p * wave a (t + log b)^2 - p * prediction (wave a t) (slope a t) (-log p)| ≤
      119 + 8*wave a t*|b-p| := by
  rcases hp.eq_or_lt with h0|h0
  · rw [← h0, zero_mul, zero_mul, sub_zero, abs_zero]
    positivity
  have hh : p*(log b)^2 ≤ 17 := by
    have d := log_cut h0 hb' h
    refine le_trans ?_ (info_cushion hp hp')
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (d.trans (le_abs_self _))) hp
  have ht := mul_le_mul_of_nonneg_left (translated_square ha t (log b)) hp
  have h1 : |p*(wave a (t+log b)^2-(wave a t^2+2*wave a t*slope a t*log b))| ≤ 119 := by
    rw [abs_mul, abs_of_nonneg hp]
    linarith only [hh, ht]
  have h2 : |(2*wave a t*slope a t)*(p*(log b-log p))| ≤ 8*wave a t*|b-p| := by
    rw [abs_mul, abs_mul, abs_mul p, abs_of_nonneg hp,abs_of_nonneg (show 0 ≤ 2*wave a t by positivity)]
    have hc := mul_le_mul_of_nonneg_left (slope_bound a t) (show 0 ≤ 2*wave a t by positivity)
    have hq := mul_le_mul hc (ratio_log h0 hb h) (by positivity) (by positivity)
    linarith only [hq]
  unfold prediction
  convert (abs_add_le _ _).trans (add_le_add h1 h2) using 2
  ring

theorem coarse_shift (ha : 0 < a) (hW : 0 ≤ wave a t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) (hpq : p ≤ q) :
    p * wave a (t+log q)^2 ≤ p * wave a t ^ 2 + 2*wave a t + 2 := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
    positivity
  have hx : |wave a (t+log q)| ≤ wave a t + -log p := by
    have hs := wave_diff ha (t+log q) t
    rw [add_sub_cancel_left, abs_of_nonpos (log_nonpos hq.le hq')] at hs
    apply abs_le.mpr
    obtain ⟨l,r⟩ := abs_le.mp hs
    constructor <;> linarith [log_le_log h hpq]
  have he := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hx.trans (le_abs_self _))) hp
  linarith only [he, mul_le_mul_of_nonneg_left (info_weight hp hp') hW, info_square hp hp']

theorem coarse_return (ha : 0 < a) (hW : 0 ≤ wave a t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : b ≤ 1) (hc : p/4 ≤ b)
    (hh : p * wave a (t+log b)^2 ≤ E*b)
    (he : E ≤ wave a t^2+2*wave a t*H) (hH : 0 ≤ H) :
    wave a t * (p-b) ≤ 2*p*(-log p+3)+2*H*b := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hc
  rcases hp.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul]
    nlinarith only [mul_nonneg hW hb0,mul_nonneg hH hb0]
  have hg := wave_diff ha (t+log b) t
  rw [add_sub_cancel_left] at hg
  have hs := (abs_le.mp (hg.trans (log_cut h hb hc))).1
  have hq : wave a t^2-2*wave a t*(-log p+3) ≤ wave a (t+log b)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs hW, sq_nonneg (wave a (t+log b)-wave a t)]
  rcases hW.eq_or_lt with hw|hw
  · rw [← hw,zero_mul]
    have := info_nonneg hp hp'
    positivity
  apply le_of_mul_le_mul_left _ hw
  linarith only [mul_le_mul_of_nonneg_left hq hp, hh, mul_le_mul_of_nonneg_right he hb0]

end Borrowing
