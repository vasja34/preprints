module

public import Borrowing.Expectations

@[expose] public section

/-! Errors for all product labels, with no minimum mass hypothesis. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {a b u : ℝ}

theorem atom_drift (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (ha : 0 ≤ info a)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    b*|a^2*u*(b^2*(test b (info a + -log u)-test b (info a)) -
       coefficient b*(-log u)*secant b (info a)^2)| ≤
    112*(a^2*secant b (info a)^2) + 192/n := by
  have hp : 0 < b := by linarith
  have hi := info_nonneg hu hu'
  have hv := weighted_increment hb hn hl (sq_nonneg a) ha hi
  have h1 := info_weight hu hu'
  have h2 := info_square hu hu'
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg a) hu)]
  unfold info at *
  rw [div_eq_mul_inv] at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left hv hu,
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ a^2*secant b (-log (a^2))^2 by positivity),
    mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity)]

theorem product_test (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (w : Catalyst n)
    (p : Spectrum m) :
    b*|b^2*(mean (branch w p) (test b)-mean w (test b)) - coefficient b*entropy p*weight b w| ≤
      304*m*weight b w := by
  have hp : 0 < b := by linarith
  have hn' : (0:ℝ) < n := by positivity
  have he : (n:ℝ)*(192/n) = 192 := by field_simp
  have hw := weight_ge_one hb w.unit
  rw [product_drift]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
  rw [mul_sum]
  refine (sum_le_sum (g:=fun i => ∑ _j : Fin m, (112*(w i^2*secant b (info (w i))^2) + 192/n)) fun i _ => ?_).trans ?_
  · apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
    rw [mul_sum]
    exact sum_le_sum fun j _ => atom_drift hb hn hl (info_pos w.unit i) (p.nonneg j) (p.le_one j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_add_distrib,he]
  unfold weight mean at *
  linarith only [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ m by positivity)]

theorem atom_square (hb : 4 ≤ b) (ha : 0 ≤ info a) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    b*|a^2*u*(test b (info a + -log u)^2-test b (info a)^2)| ≤
      40*(a^2*secant b (info a)^2) := by
  have hv := test_square_increment hb ha (info_nonneg hu hu')
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg a) hu)]
  have hw := show 0 ≤ a^2*secant b (info a)^2 by positivity
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg a) hu),
    mul_le_mul_of_nonneg_right (info_weight hu hu') hw,
    mul_le_mul_of_nonneg_right (info_square hu hu') hw]

theorem product_square_test (hb : 4 ≤ b) (w : Catalyst n) (p : Spectrum m) :
    b*|weight b (branch w p)-weight b w| ≤ 40*m*weight b w := by
  have hp : 0 < b := by linarith
  rw [weight_identity hb (branch_unit w p)]
  nth_rw 1 [weight_identity hb w.unit]
  rw [add_sub_add_left_eq_sub,
    mean_diff]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
  rw [mul_sum]
  refine (sum_le_sum (g:=fun i => ∑ _j : Fin m, 40*(w i^2*secant b (info (w i))^2)) fun i _ => ?_).trans ?_
  · apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
    rw [mul_sum]
    exact sum_le_sum fun j _ => atom_square hb (info_pos w.unit i) (p.nonneg j) (p.le_one j)
  simp only [weight,mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  exact le_of_eq (by ring)

end Borrowing
