module

public import Borrowing.Uniform

@[expose] public section

/-! Equality in the finite entropy estimate forces a signed first-order displacement. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {b : ℝ}

def signedRate (r p : Spectrum m) := π * (entropy p - entropy r)

theorem abs_signed (r p : Spectrum m) : |signedRate r p| = π*gap r p := by
  rw [signedRate,abs_mul,abs_of_pos pi_pos,gap]

def drift (b : ℝ) (u v : Fin n → ℝ) (f : ℝ → ℝ) :=
  2 * b^2 * ∑ i, u i * f (info (u i)) * (v i-u i)

theorem drift_freeze (hb : 4 ≤ b) {u v : Fin n → ℝ} (hu : ∑ i, u i^2 = 1)
    (hv : ∑ i, v i^2 = 1) (hu' : ∀ i, 0 ≤ u i) (hv' : ∀ i, 0 ≤ v i) :
    b*|b^2*(mean v (test b)-mean u (test b))-drift b u v (test b)| ≤
    9*(b^2*lengthOf (fun i => v i-u i))^2 +
    32*weight b u*(b^2*lengthOf (fun i => v i-u i)) := by
  let t := fun i => v i-u i
  have hp : 0 < b := by linarith
  have ha : b*|mean v (test b)-mean u (test b)-2*∑ i, u i*test b (info (u i))*t i| ≤
      9*b^2*lengthOf t^2 + 32*(weight b u * lengthOf t) := by
    unfold mean
    rw [mul_sum (a:=2), ← sum_sub_distrib,← sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
    rw [mul_sum]
    have hs := sum_le_sum (s:=univ) fun i _ =>
      frozen_cell hb (hu' i) (hv' i) (info_pos hu i) (info_pos hv i)
    simp only [mul_assoc] at hs ⊢
    rw [sum_add_distrib] at hs
    apply hs.trans
    have hr := mul_le_mul_of_nonneg_left (secant_term hb hu t) (show (0:ℝ) ≤ 32 by norm_num)
    rw [length_sq]
    simp only [mul_assoc,← mul_sum,t] at hr ⊢
    linarith only [hr]
  unfold drift
  rw [mul_comm 2,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg b)]

theorem signed_product (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (w : Catalyst n) (r p : Spectrum m) :
    b*|b^2*(mean (branch w p) (test b)-mean (branch w r) (test b)) -
        signedRate r p * weight b w| ≤ 624*m*weight b w := by
  have ha := product_test hb hn hl w p
  have hr := product_test hb hn hl w r
  have hp : 0 < b := by linarith
  have hc : 0 ≤ π-coefficient b := by
    apply sub_nonneg.mpr
    unfold coefficient
    linarith only [rate_pi hb,mul_pos hp (rate_pos hb)]
  have hg := gap_le_card r p
  have he := mul_le_mul (coefficient_loss hb) hg (abs_nonneg _) (by norm_num)
  have ht : 0 ≤ weight b w := zero_le_one.trans (weight_ge_one hb w.unit)
  have hΔ : b*|((π-coefficient b)*(entropy p-entropy r))*weight b w| ≤
      16*(m:ℝ)*weight b w := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hc]
    unfold gap at he
    linarith only [mul_le_mul_of_nonneg_right he ht]
  have hmul (x : ℝ) : b*|x| = |b*x| := by rw [abs_mul,abs_of_pos hp]
  rw [hmul] at ha hr hΔ ⊢
  unfold signedRate
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hr).1,
    (abs_le.mp hr).2,(abs_le.mp hΔ).1,(abs_le.mp hΔ).2]

end Borrowing
