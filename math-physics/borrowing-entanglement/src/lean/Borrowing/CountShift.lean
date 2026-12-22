module

public import Borrowing.CountComparison

@[expose] public section

/-! A short change of threshold covers all count discrepancies at large heights. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n k : ℕ} {x Q : ℝ}

def shiftBudget (m k : ℕ) := 4*(1 + 2*polyBound m (2*k) 0 + missingCost m k)
def adjustment (m k : ℕ) (L x Q : ℝ) := shiftBudget m k *Q / height k L x ^ k

theorem shift_ge (m k : ℕ) : 4 ≤ shiftBudget m k := by
  unfold shiftBudget
  linarith only [poly_nonneg m (2*k) 0,cost_missing_nonneg m k]

theorem shift_pos (m k : ℕ) : 0 < shiftBudget m k := by linarith [shift_ge m k]

theorem smooth_upper (k : ℕ) [NeZero k] [NeZero m] {L : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ L) (p : Spectrum m) :
    smoothed k L x p ≤ shiftBudget m k * height k L x ^ (2*k) := by
  have ht := polynomial_leading k hx hx' p
  have hh := height_base k hx hx'
  have hl := (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) hh).trans ht)
  have hd : 1+2*polyBound m (2*k) 0 ≤ shiftBudget m k := by
    unfold shiftBudget
    linarith only [poly_nonneg m (2*k) 0,cost_missing_nonneg m k]
  linarith only [hl,mul_le_mul_of_nonneg_right hd (pow_nonneg (zero_le_one.trans hh) (2*k))]

theorem smooth_lower (k : ℕ) [NeZero k] [NeZero m] {L : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ L) (p : Spectrum m) (h : shiftBudget m k ≤ height k L x) :
    height k L x ^ (2*k) / 2 ≤ smoothed k L x p := by
  have hb := height_base k hx hx'
  have hp := zero_lt_one.trans_le hb
  have ht := polynomial_leading k hx hx' p
  have he := (mul_le_mul_of_nonneg_left (neg_le_abs _) hp.le).trans ht
  have hc : 2*polyBound m (2*k) 0 ≤ height k L x/2 := by
    unfold shiftBudget at h
    linarith only [h,poly_nonneg m (2*k) 0,cost_missing_nonneg m k]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le (2*k))]

theorem adjustment_range (m k : ℕ) [NeZero k] {L : ℝ} (hx : 0 ≤ x) (hx' : x ≤ L)
    (h : shiftBudget m k ≤ height k L x) (hq : 1 ≤ Q)
    (hd : shiftBudget m k * Q ≤ height k L x ^ k) :
    0 < adjustment m k L x Q ∧ adjustment m k L x Q ≤ 1 ∧ x+adjustment m k L x Q ≤ L := by
  have hb := height_base k hx hx'
  have hp := zero_lt_one.trans_le hb
  have hu : adjustment m k L x Q ≤ 1 := by
    rw [adjustment,div_le_iff₀ (by positivity),one_mul]
    exact hd
  exact ⟨div_pos (mul_pos (shift_pos m k) (zero_lt_one.trans_le hq)) (by positivity),hu,
    by linarith only [hu,h,shift_ge m k,height_right k hx hx']⟩

theorem shifted_smoothed (k : ℕ) [NeZero k] [NeZero m] {L : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ L) {r p : Spectrum m} (hg : accuracy k L r p Q)
    (h : shiftBudget m k ≤ height k L x) (hd : shiftBudget m k * Q ≤ height k L x ^ k) :
    smoothed k L x p ≤
      (1+adjustment m k L x Q/2) * smoothed k L x r - missingCost m k := by
  have hp := zero_lt_one.trans_le (height_base k hx hx')
  have hc := (adjustment_range m k hx hx' h hg.1 hd).1
  have ht := (le_abs_self _).trans (matched_polynomial k hx hx' hg)
  have hv := smooth_lower k hx hx' r h
  have he : adjustment m k L x Q * height k L x ^ (2*k) =
      shiftBudget m k * Q * height k L x ^ k := by
    rw [adjustment,two_mul k,pow_add,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  unfold shiftBudget at he
  have hh := one_le_mul_of_one_le_of_one_le hg.1 (one_le_pow₀ (n:=k) (height_base k hx hx'))
  have hm := le_mul_of_one_le_right (cost_missing_nonneg m k) hh
  linarith only [ht,mul_le_mul_of_nonneg_left hv hc.le,he,hm,hh]

theorem shifted_count (k : ℕ) [NeZero k] [NeZero n] [NeZero m]
    (hx : 0 ≤ x) (hx' : x ≤ log n) {r p : Spectrum m} (hg : accuracy k (log n) r p Q)
    (h : shiftBudget m k ≤ height k (log n) x)
    (hd : shiftBudget m k * Q ≤ height k (log n) x ^ k) :
    productCount k n p x ≤ productCount k n r (x+adjustment m k (log n) x Q) := by
  obtain ⟨h1,h2,h3⟩ := adjustment_range m k hx hx' h hg.1 hd
  have hr := stretch_count k hx (le_add_of_nonneg_right h1.le) h3 (by linarith) r
  rw [add_sub_cancel_left] at hr
  exact (majorize_count k hx' p).trans
    ((mul_le_mul_of_nonneg_left (shifted_smoothed k hx hx' hg h hd) (exp_pos x).le).trans hr)

end Borrowing
