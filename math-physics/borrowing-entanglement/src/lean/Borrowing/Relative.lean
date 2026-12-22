module

public import Borrowing.Support
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Binary targets approaching a vertex defeat uniform relative error. -/
noncomputable section
namespace Borrowing
open Real Finset

def binary (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1) : Spectrum 2 :=
  ⟨![1-t,t],by intro j; fin_cases j <;> simp <;> linarith,by simp [Fin.sum_univ_two]⟩

variable {x : ℝ}

theorem fourth_le (hx : 0 < x) (hx' : x < 1/2) : x^4 < 1 := by
  have h := pow_le_pow_left₀ hx.le hx'.le 4
  linarith

def rare (x : ℝ) (hx : 0 < x) (hx' : x < 1/2) := binary (x^4) (by positivity) (fourth_le hx hx').le

theorem rare_entropy (hx : 0 < x) (hx' : x < 1/2) :
    0 < entropy (rare x hx hx') ∧ entropy (rare x hx hx') ≤ 5*x^3 := by
  have hp : 0 < x^4 := by positivity
  have hp' := fourth_le hx hx'
  have h := sub_pos.mpr hp'
  unfold entropy
  rw [Fin.sum_univ_two]
  change 0 < (1-x^4)* -log (1-x^4) + x^4* -log (x^4) ∧
    (1-x^4)* -log (1-x^4) + x^4* -log (x^4) ≤ _
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h.le (info_nonneg h.le (by linarith)))
      (mul_pos hp (neg_pos.mpr (log_neg hp hp')))
  · have hu := log_product_bound (by norm_num : (0:ℝ)<1) h.le
    rw [log_one,div_one] at hu
    rw [log_pow]
    norm_num
    linarith only [hu,mul_le_mul_of_nonneg_left (info_weight hx.le (by linarith)) (pow_nonneg hx.le 3),
      mul_le_mul_of_nonneg_left (show x ≤ 1 by linarith) (pow_nonneg hx.le 3)]

theorem rare_gap (hx : 0 < x) (hx' : x < 1/2) :
    x^2/2 ≤ rootSum (rare x hx hx') - 1 := by
  have hp : 0 < x^4 := by positivity
  have hp' := fourth_le hx hx'
  have h1 : 1-x^4 ≤ √(1-x^4) := by
    nlinarith [sq_sqrt (sub_nonneg.mpr hp'.le),sqrt_nonneg (1-x^4)]
  have h2 : √(x^4) = x^2 := by rw [show x^4 = (x^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  unfold rootSum
  rw [Fin.sum_univ_two]
  change _ ≤ √(1-x^4) + √(x^4) - 1
  rw [h2]
  have h3 : x^2 ≤ 1/2 := by nlinarith
  linarith only [h1,mul_le_mul_of_nonneg_left h3 (sq_nonneg x)]

theorem no_relative_bound (n : ℕ) [NeZero n] (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R) :
    ∃ p : Spectrum 2, 0 < entropy p ∧ R < log n * best n (purePair 2) p / entropy p := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hl := log_pos hn'
  have hs : 0 < √((n:ℝ)*2) := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between (show (0:ℝ) < min (1/2) (log n/(10*R*√((n:ℝ)*2))) by
    exact lt_min (by norm_num) (by positivity))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx'
  rw [lt_div_iff₀ (by positivity)] at h2
  let p := rare x hx h1
  obtain ⟨he,hu⟩ := rare_entropy hx h1
  refine ⟨p,he,?_⟩
  rw [lt_div_iff₀ he]
  have hp : (suppSize p:ℝ) ≤ 2 := by exact_mod_cast
    (show suppSize p ≤ 2 by simpa only [suppSize,card_univ,Fintype.card_fin] using
      (card_filter_le (s:=univ) (fun j => p j ≠ 0)))
  have hv : x^2/2 ≤ √((n:ℝ)*2)*best n (purePair 2) p :=
    (rare_gap hx h1).trans ((optimal_obstruction p).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp (by positivity)))
        (best_nonneg _ _)))
  apply lt_of_mul_lt_mul_left _ hs.le
  change _* (R * entropy (rare x hx h1)) < _
  linarith only [mul_le_mul_of_nonneg_left hv hl.le,mul_lt_mul_of_pos_right h2 (pow_pos hx 2),
    mul_le_mul_of_nonneg_left hu (mul_pos hs hR).le]

end Borrowing
