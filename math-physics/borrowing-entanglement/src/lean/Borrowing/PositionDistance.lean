module

public import Borrowing.CountShift

@[expose] public section

/-! The squared amplitude error at rank i is bounded by a multiple of 1/i. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m k n : ℕ} {x u z Q : ℝ} {p r : Spectrum m}

def positionBudget (m k : ℕ) := (m:ℝ) + shiftBudget m k * shiftBudget m k ^ (2*k)

theorem position_budget_pos (m k : ℕ) : 0 < positionBudget m k := by
  have := shift_pos m k
  unfold positionBudget
  positivity

theorem shift_cubic (m k : ℕ) [NeZero k] : shiftBudget m k ^ 3 ≤ positionBudget m k := by
  have hh : 1 ≤ shiftBudget m k := by linarith [shift_ge m k]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have he := pow_le_pow_right₀ hh (show 2 ≤ 2*k by omega)
  unfold positionBudget
  linarith only [mul_le_mul_of_nonneg_left he (shift_pos m k).le,show (0:ℝ) ≤ m by positivity]

theorem level_decay (x : ℝ) (hu : 0 ≤ u) (hz : level (x+u) ≤ z) :
    level x - z ≤ level x * u := by
  rw [level,neg_add,add_div,exp_add] at hz
  unfold level
  linarith only [hz,mul_le_mul_of_nonneg_left (add_one_le_exp (-u/2)) (exp_pos (-x/2)).le,
    mul_nonneg (exp_pos (-x/2)).le hu]

theorem back_to_mass {i C : ℝ} (h : i ≤ exp x*C) :
    i*level x^2 ≤ C := by
  rw [level_sq,exp_neg,← div_eq_mul_inv,div_le_iff₀' (exp_pos x)]
  exact h

theorem high_position [NeZero k] [NeZero n] [NeZero m] (i : Fin (n*m)) (hg : accuracy k (log n) r p Q)
    (hx : 0 ≤ x) (hx' : x ≤ log n) (he : heightsAt k p i = level x)
    (ha : heightsAt k r i ≤ heightsAt k p i) (hh : shiftBudget m k ≤ height k (log n) x)
    (hu : shiftBudget m k * Q ≤ height k (log n) x ^ k) :
    slot i * (heightsAt k p i-heightsAt k r i)^2 ≤ positionBudget m k * Q^2 := by
  have hs := (count_rank k p i x).mp he.ge
  have ht := (count_rank k r i _).mpr (hs.trans (shifted_count k hx hx' hg hh hu))
  have hn := back_to_mass ((hs.trans (majorize_count k hx' p)).trans
    (mul_le_mul_of_nonneg_left (smooth_upper k hx hx' p) (exp_pos _).le))
  have hp := (adjustment_range m k hx hx' hh hg.1 hu).1
  have hw := zero_lt_one.trans_le (height_base k hx hx')
  rw [he] at ha ⊢
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ha)
    (level_decay x hp.le ht) 2) (slot_pos i).le).trans
  rw [mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (shift_cubic m k) (sq_nonneg Q))
  rw [adjustment,Nat.mul_comm 2 k,pow_mul,div_pow]
  exact le_of_eq (by field_simp)

theorem larger_position [NeZero k] [NeZero n] [NeZero m] (i : Fin (n*m)) (hg : accuracy k (log n) r p Q)
    (ha : heightsAt k r i ≤ heightsAt k p i) :
    slot i * (heightsAt k p i-heightsAt k r i)^2 ≤ positionBudget m k * Q^2 := by
  have hQ := le_mul_of_one_le_right (position_budget_pos m k).le (one_le_pow₀ (n:=2) hg.1)
  have hr := heights_nonneg k r i
  have ht := pow_le_pow_left₀ (sub_nonneg.mpr ha) (sub_le_self (heightsAt k p i) hr) 2
  rcases (hr.trans ha).eq_or_lt with hz|hz
  · apply (mul_le_mul_of_nonneg_left ht (slot_pos i).le).trans
    rw [← hz,zero_pow (by decide : 2≠0),mul_zero]
    exact (position_budget_pos _ _).le.trans hQ
  let x := -2*log (heightsAt k p i)
  have he : heightsAt k p i = level x := by
    unfold x level
    rw [show -(-2*log (heightsAt k p i))/2 = log (heightsAt k p i) by ring,exp_log hz]
  have hx : 0 ≤ x := level_le_one.mp (he.ge.trans (heights_le_one k p i))
  have hs := (count_rank k p i x).mp he.ge
  have hb := shift_pos m k
  rcases le_total (log n) x with hx'|hx'
  · apply (mul_le_mul_of_nonneg_left ht (slot_pos i).le).trans
    rw [he]
    apply le_trans _ hQ
    exact (back_to_mass (hs.trans (all_beyond k hx' p))).trans (le_add_of_nonneg_right (by positivity))
  rcases le_total (height k (log n) x) (shiftBudget m k) with hh|hh
  · apply (mul_le_mul_of_nonneg_left ht (slot_pos i).le).trans
    rw [he]
    apply (back_to_mass (hs.trans (majorize_count k hx' p))).trans
    have hv := pow_le_pow_left₀ (zero_le_one.trans (height_base k hx hx')) hh (2*k)
    apply le_trans _ hQ
    exact (smooth_upper k hx hx' p).trans ((mul_le_mul_of_nonneg_left hv hb.le).trans
      (le_add_of_nonneg_left (by positivity)))
  rcases le_total (shiftBudget m k * Q) (height k (log n) x ^ k) with hu|hu
  · exact high_position i hg hx hx' he ha hh hu
  apply (mul_le_mul_of_nonneg_left ht (slot_pos i).le).trans
  rw [he]
  apply (back_to_mass (hs.trans (majorize_count k hx' p))).trans
  apply (smooth_upper k hx hx' p).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (shift_cubic m k) (sq_nonneg Q))
  rw [Nat.mul_comm 2 k,pow_mul]
  have hh' := zero_lt_one.trans_le (height_base k hx hx')
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hh'.le k) hu 2) hb.le]

theorem moment_position [NeZero k] [NeZero n] [NeZero m] (i : Fin (n*m)) (hg : accuracy k (log n) r p Q) :
    slot i * (heightsAt k p i-heightsAt k r i)^2 ≤ positionBudget m k * Q^2 := by
  rcases le_total (heightsAt k r i) (heightsAt k p i) with h|h
  · exact larger_position i hg h
  · rw [← neg_sub (heightsAt k r i),neg_sq]
    exact larger_position i (accuracy_symm hg) h

end Borrowing
