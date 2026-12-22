module

public import Borrowing.Lists

@[expose] public section

/-! Bounds on weighted information, with zero terms included. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {p b : ℝ} {m : ℕ}

theorem info_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ -log p :=
  neg_nonneg.mpr (log_nonpos hp hp')

theorem info_moment (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    p * (-log p)^k ≤ (k.factorial:ℝ) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h, zero_mul]
    positivity
  have ha := pow_div_factorial_le_exp _ (info_nonneg hp hp') k
  rw [exp_neg, exp_log h, ← one_div, div_le_div_iff₀ (by positivity) h] at ha
  simpa only [mul_comm p, one_mul] using ha

theorem info_weight (hp : 0 ≤ p) (hp' : p ≤ 1) : p * (-log p) ≤ 1 := by
  simpa using info_moment hp hp' 1

theorem info_square (hp : 0 ≤ p) (hp' : p ≤ 1) : p * (-log p)^2 ≤ 2 := by
  simpa [Nat.factorial] using info_moment hp hp' 2

theorem info_cushion (hp : 0 ≤ p) (hp' : p ≤ 1) : p * (-log p + 3)^2 ≤ 17 := by
  linarith only [hp', info_square hp hp', info_weight hp hp']

theorem entropy_le_card (p : Spectrum m) : entropy p ≤ m := by
  have h := sum_le_sum (s:=univ) fun i _ => info_weight (p.nonneg i) (p.le_one i)
  simpa [entropy] using h

theorem log_product_bound {t : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    p * (-log p) ≤ p * log t + (1/t - p) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_add,sub_zero]
    positivity
  have v := log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos ht h))
  rw [log_div one_ne_zero (mul_pos ht h).ne', log_one, log_mul ht.ne' h.ne'] at v
  have r : p * (1/(t*p)) = 1/t := by field_simp
  linarith only [mul_le_mul_of_nonneg_left v h.le,r]

theorem entropy_le_log [NeZero m] (p : Spectrum m) : entropy p ≤ log m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h := sum_le_sum (s:=univ) fun i _ => log_product_bound hm (p.nonneg i)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, p.unit, one_mul] at h
  simpa only [entropy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div, div_self hm.ne',
    sub_self,add_zero] using h

def uniform (m : ℕ) [NeZero m] : Spectrum m :=
  ⟨fun _ => 1/(m:ℝ),fun _ => by dsimp; positivity, by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
    exact div_self (by exact_mod_cast NeZero.ne m)⟩

theorem uniform_entropy [NeZero m] : entropy (uniform m) = log m := by
  unfold entropy
  change ∑ _i : Fin m, (1/(m:ℝ)) * -log (1/(m:ℝ)) = _
  rw [log_div one_ne_zero (by exact_mod_cast NeZero.ne m), log_one, zero_sub, neg_neg,
    ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div,div_self (by exact_mod_cast NeZero.ne m),one_mul]

/-- Relative logarithm in a branch carrying at least a quarter of its usual share. -/
theorem ratio_log (hp : 0 < p) (hb : 0 < b) (hc : p/4 ≤ b) :
    p*|log b - log p| ≤ 4*|b-p| := by
  rcases le_total p b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hp h)),abs_of_nonneg (sub_nonneg.mpr h)]
    have u := log_le_sub_one_of_pos (div_pos hb hp)
    rw [log_div hb.ne' hp.ne',le_sub_iff_add_le, le_div_iff₀ hp] at u
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log hb h)),abs_of_nonpos (sub_nonpos.mpr h)]
    have u := log_le_sub_one_of_pos (div_pos hp hb)
    rw [log_div hp.ne' hb.ne', le_sub_iff_add_le, le_div_iff₀ hb] at u
    nlinarith only [u, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (log_le_log hb h))]

theorem log_cut (hp : 0 < p) (hb : b ≤ 1) (hc : p/4 ≤ b) :
    |log b| ≤ -log p+3 := by
  have hb' : 0 < b := (by positivity : 0 < p/4).trans_le hc
  have h := log_le_log (show 0 < p/4 by positivity) hc
  rw [log_div hp.ne' (by norm_num)] at h
  rw [abs_of_nonpos (log_nonpos hb'.le hb)]
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]

end Borrowing
