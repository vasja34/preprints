module

public import Borrowing.MomentCancellation
public import Borrowing.Thresholds

@[expose] public section

/-! Uniform control of labels not present at the threshold, including tiny branches. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k n m : ℕ} {L x p h : ℝ}

def missingBound (k : ℕ) := exp 1 * ((4*k).factorial:ℝ)

theorem missing_one (k : ℕ) : 1 ≤ missingBound k := by
  have h : (1:ℝ) ≤ (4*k).factorial := by exact_mod_cast Nat.factorial_pos _
  exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by norm_num)) h

theorem missing_weight (k : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p*(1+ -log p)^(4*k) ≤ missingBound k := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact zero_le_one.trans (missing_one k)
  have hh := info_nonneg hp hp'
  have hv := pow_div_factorial_le_exp _ (show 0 ≤ 1+ -log p by positivity) (4*k)
  rw [exp_add,exp_neg,exp_log h,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) h] at hv
  rw [missingBound,mul_comm p]
  exact hv

theorem missing_height (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L)
    (hh : x < h) : |height k L (x-h)| ≤ (1+h)^2 := by
  have hl := hx.trans hx'
  have hp := hx.trans hh.le
  have hc := curve_pos k hl
  have ht := curve_shallow k hl
  have ha : curve k L ≤ 1 := by linarith only [ht,mul_nonneg hc.le hl]
  have hb : curve k L * (h-x)*(L+(h-x)) ≤ h*(1+h) := by
    have he : curve k L * (L+(h-x)) ≤ 1+h := by
      linarith only [ht,mul_nonneg hc.le hx,mul_le_mul_of_nonneg_right ha hp,hc]
    rw [mul_right_comm,mul_comm h]
    exact mul_le_mul he (by linarith) (sub_nonneg.mpr hh.le) (by positivity)
  have hd := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hh.le)) (add_nonneg hl (sub_nonneg.mpr hh.le))
  unfold height
  rw [abs_le]
  constructor <;> linarith only [hb,hd,hp,sq_nonneg h]

theorem missing_term (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hh : x < -log p) :
    p * height k L (x- -log p)^(2*k) ≤ missingBound k := by
  apply le_trans _ (missing_weight k hp hp')
  apply mul_le_mul_of_nonneg_left _ hp
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (missing_height k hx hx' hh) (2*k)
  rw [Even.pow_abs (even_two_mul k),← pow_mul,show 2*(2*k)=4*k by omega] at h1
  exact h1

theorem all_beyond (k : ℕ) [NeZero n] (hx : log n ≤ x) (p : Spectrum m) :
    productCount k n p x ≤ exp x * m := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he := sum_le_sum (s:=univ) fun j _ => count_le_size k n (p j) x
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right ((log_le_iff_le_exp hn).mp hx) (by positivity))

end Borrowing
