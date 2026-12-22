module

public import Borrowing.Missing

@[expose] public section

/-! Integer counts are trapped by a smooth polynomial and its one-step stretch. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k n m : ℕ} {x y p : ℝ}

def missingCost (m k : ℕ) := (m:ℝ)*(1+2*missingBound k)

theorem cost_missing_nonneg (m k : ℕ) : 0 ≤ missingCost m k := by
  have := missing_one k
  unfold missingCost
  exact mul_nonneg (by positivity) (by linarith)

theorem reweight (k : ℕ) (L x : ℝ) (hp : 0 < p) :
    exp x * (p*height k L (x- -log p)^(2*k)) = census k L (x- -log p) := by
  rw [census,sub_neg_eq_add,exp_add,exp_log hp,mul_assoc]

theorem majorize_branch (k : ℕ) [NeZero k] [NeZero n] (hx' : x ≤ log n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    branchCount k n p x ≤ exp x * (p*height k (log n) (x- -log p)^(2*k)) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,if_zero,zero_mul,mul_zero]
  rcases le_or_gt (-log p) x with hx|hx
  · have hu : x - -log p ≤ log n := by linarith [info_nonneg hp hp']
    rw [if_active k h (sub_nonneg.mpr hx) hu,reweight k _ x h]
    exact Nat.floor_le (census_positive k (sub_nonneg.mpr hx) hu).le
  rw [if_absent k n h hx]
  exact mul_nonneg (exp_pos x).le (mul_nonneg hp ((even_two_mul k).pow_nonneg _))

theorem majorize_count (k : ℕ) [NeZero k] [NeZero n] (hx' : x ≤ log n) (p : Spectrum m) :
    productCount k n p x ≤ exp x * smoothed k (log n) x p := by
  simp only [smoothed,shiftedSum,pow_zero,mul_one,mul_sum,productCount]
  exact sum_le_sum fun j _ => majorize_branch k hx' (p.nonneg j) (p.le_one j)

theorem stretch_branch (k : ℕ) [NeZero k] [NeZero n] (hx : 0 ≤ x)
    (h : x ≤ y) (hy : y ≤ log n) (hd : y ≤ x+1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1+(y-x)/2)*(exp x * (p*height k (log n) (x- -log p)^(2*k))) ≤
    branchCount k n p y + exp x * (1+2*missingBound k) := by
  have he : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have hc := exp_pos x
  have hm : 0 ≤ missingBound k := zero_le_one.trans (missing_one k)
  have ha : 0 ≤ 1+(y-x)/2 := by linarith
  have ht := count_nonneg k n p y
  rcases hp.eq_or_lt with h0|h0
  · subst p
    rw [zero_mul,mul_zero,mul_zero]
    exact add_nonneg (count_nonneg _ _ _ _) (by positivity)
  rcases le_or_gt (-log p) x with h1|h1
  · have h2 : y - -log p ≤ log n := by linarith [info_nonneg hp hp']
    have hs := count_stretch k (sub_nonneg.mpr h1) (show x - -log p ≤ y - -log p by linarith) h2
    rw [show y - -log p - (x - -log p) = y-x by ring] at hs
    rw [if_active k h0 (by linarith) h2,reweight k _ x h0]
    linarith only [hs,Nat.lt_floor_add_one (census k (log n) (y - -log p)),he,mul_nonneg hc.le hm]
  have hv := missing_term k hx (h.trans hy) hp hp' h1
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hc.le) ha).trans
  linarith only [mul_le_mul_of_nonneg_right (show 1+(y-x)/2 ≤ 2 by linarith)
    (mul_nonneg hc.le hm),ht,hc]

theorem stretch_count (k : ℕ) [NeZero k] [NeZero n] (hx : 0 ≤ x)
    (h : x ≤ y) (hy : y ≤ log n) (hd : y ≤ x+1) (p : Spectrum m) :
    exp x * ((1+(y-x)/2) * smoothed k (log n) x p - missingCost m k) ≤
    productCount k n p y := by
  have ht := sum_le_sum (s:=univ) fun j _ =>
    stretch_branch k hx h hy hd (p.nonneg j) (p.le_one j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← mul_sum] at ht
  simp only [smoothed,shiftedSum,pow_zero,mul_one,missingCost,productCount]
  linarith only [ht]

end Borrowing
