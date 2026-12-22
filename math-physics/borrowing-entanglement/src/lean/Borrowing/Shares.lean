module

public import Borrowing.BranchControl

@[expose] public section

/-! One-sided control of selected fractions on either side of the predicted height. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {a p q t E W H c K k : ℝ}

theorem surplus (hW : 0 ≤ W) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ p)
    (hk : 1 ≤ K) (hH : 0 ≤ H) (hH' : H ≤ K)
    (he : W^2-2*W*H ≤ E)
    (hb : 0 < q → p ≤ q → E*q ≤ p*W^2+2*W+2) :
    W*|q-p| ≤ 12*K + W*(p-q) := by
  rcases le_or_gt q p with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  rw [abs_of_pos (sub_pos.mpr h)]
  by_cases hw : W < 1
  · nlinarith only [hk, hw, mul_le_of_le_one_right hW hq', mul_nonneg hW hp]
  have hw' := le_of_not_gt hw
  have h₁ := hb (hp.trans_lt h) h.le
  have h₂ := mul_le_mul_of_nonneg_right he hq
  have h₃ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hH hq').trans hH') hW
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hw')
  linarith only [h₁,h₂,h₃, hw',mul_le_mul_of_nonneg_left hk hW]

theorem small_share (hW : 0 ≤ W) (hc : |c| ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hqp : q ≤ p/4) (hk : 1 ≤ K) (hH : 0 ≤ H) (hH' : H ≤ K)
    (he : prediction W c H ≤ E) :
    E*q ≤ p*prediction W c (-log p) + 300*K^2 + 8*W*(p-q) +
      p/4*(E-prediction W c H) := by
  have h0 := info_nonneg hp hp'
  have h1 := (prediction_bounds hW hc h0).1
  have h2 := (prediction_bounds hW hc hH).2
  have h3 := mul_le_mul_of_nonneg_right (sub_nonneg.mpr he) hq
  have h4 := mul_le_mul_of_nonneg_left hqp (sub_nonneg.mpr he)
  have h5 := mul_le_mul_of_nonneg_left
    (show W^2+2*W*H ≤ 2*W^2+K^2 by
      nlinarith only [sq_nonneg (W-K),mul_le_mul_of_nonneg_left hH' hW]) hq
  have h6 := mul_le_mul_of_nonneg_left hqp (show 0 ≤ 2*W^2+K^2 by positivity)
  have h7 := mul_le_mul_of_nonneg_left (sq_nonneg (W-2*(-log p))) hp
  have h8 := mul_le_of_le_one_left (sq_nonneg K) hp'
  linarith only [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hq,
    h4,h5,h6,h7,h8,info_square hp hp',mul_nonneg hW (sub_nonneg.mpr (show q ≤ p by linarith)),
    one_le_pow₀ hk (n:=2)]

/-- Sum this inequality over all branches. The signed discrepancy sums to zero. -/
theorem upper_share (ha : 0 < a) (hW : 0 ≤ wave a t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hk : 1 ≤ K) (hH : 0 ≤ H) (hH' : H ≤ K)
    (he : prediction (wave a t) (slope a t) H ≤ E)
    (hb : 0 < q → E*q ≤ p*wave a (t+log q)^2) :
    E*q ≤ p*prediction (wave a t) (slope a t) (-log p) + 300*K^2 +
      8*wave a t*(p-q) + p/4*(E-prediction (wave a t) (slope a t) H) := by
  rcases le_or_gt q (p/4) with h|h
  · exact small_share hW (slope_bound _ _) hp hp' hq h hk hH hH' he
  have hq0 := lt_of_le_of_lt (by positivity : 0 ≤ p/4) h
  have hv := surplus hW hq hq' hp hk hH hH'
    ((prediction_bounds hW (slope_bound _ _) hH).1.trans he)
    (fun hh hh' => (hb hh).trans (coarse_shift ha hW hp hp' hh hq' hh'))
  have ht := (abs_le.mp (weighted_shift ha hW hp hp' hq0 hq' h.le)).2
  have hx : K ≤ K^2 := by nlinarith
  linarith only [hk,hx, hv, ht, hb hq0, mul_nonneg hp (sub_nonneg.mpr he)]

theorem rank_rounding (hk : 1 ≤ k) (hW : 0 ≤ W) (hw : W ≤ log k+2) :
    W * (1/k) ≤ 2 ∧ W^2*(1/k) ≤ 4 := by
  have kp := zero_lt_one.trans_le hk
  have hs := log_le_sub_one_of_pos (sqrt_pos.mpr kp)
  rw [log_sqrt kp.le] at hs
  have hw' : W ≤ 2*√k := by linarith
  have hs' := pow_le_pow_left₀ hW hw' 2
  rw [mul_pow,sq_sqrt kp.le] at hs'
  constructor
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ kp]
    nlinarith only [hs',hk,sq_nonneg (W-2)]
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ kp]
    linarith

theorem inflated_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (hW : 0 ≤ W)
    (hK : 1 ≤ K) (hH : 0 ≤ H) (hH' : H ≤ K)
    (he : E ≤ W^2+2*W*H) (hv : W*(p-p/4) ≤ 2*p*(-log p+3)+2*H*(p/4)) :
    E*(p/4) ≤ 100*K^2 := by
  have h1 := mul_le_mul_of_nonneg_left hv hW
  have h2 := mul_le_mul_of_nonneg_left (sq_nonneg (W-4*(-log p+3))) hp
  have h3 := mul_le_mul_of_nonneg_left (sq_nonneg (W-2*H)) hp
  have h4 := mul_le_of_le_one_left (sq_nonneg H) hp'
  linarith only [mul_le_mul_of_nonneg_left he hp, h1,h2,h3,h4,info_cushion hp hp',
    pow_le_pow_left₀ hH hH' 2,one_le_pow₀ hK (n:=2)]

end Borrowing
