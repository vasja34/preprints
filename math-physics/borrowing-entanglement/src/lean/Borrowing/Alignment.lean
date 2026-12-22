module

public import Borrowing.Velocity

@[expose] public section

/-! The signed comparison has a relative error controlled by the input second moment. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {b : ℝ}

theorem weight_compare (hb : 4 ≤ b) (hm : 80*(m:ℝ) ≤ b) (w : Catalyst n) (r : Spectrum m) :
    weight b w ≤ 2*weight b (branch w r) := by
  have ht := product_square_test hb w r
  have hp : 0 < b := by linarith
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,mul_le_mul_of_nonneg_left
    (neg_le_abs (weight b (branch w r)-weight b w)) hp.le,
    mul_le_mul_of_nonneg_right hm (zero_le_one.trans (weight_ge_one hb w.unit))]

def alignmentBound (m : ℕ) (P Y : ℝ) :=
  9*Y^2+32*Y+2*(624*m+40*m*|P|)

theorem align (hb : 4 ≤ b) (hm : 80*(m:ℝ) ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (w : Catalyst n) (r p : Spectrum m) :
    b*|drift b (branch w r) (branch w p) (test b) - signedRate r p * weight b (branch w r)| ≤
    alignmentBound m (signedRate r p) (b^2 * cost w r p) * weight b (branch w r) := by
  have hp : 0 < b := by linarith
  have hd := drift_freeze hb (branch_unit w r) (branch_unit w p)
    (branch_nonneg w r) (branch_nonneg w p)
  have he : lengthOf (fun i => branch w p i-branch w r i) = cost w r p := cost_symm w p r
  rw [he] at hd
  have hs := signed_product hb hn hl w r p
  have ht := product_square_test hb w r
  have h0 := mul_le_mul_of_nonneg_left ht (abs_nonneg (signedRate r p))
  have h1 := mul_le_mul_of_nonneg_right (weight_ge_one hb (branch_unit w r))
    (sq_nonneg (b^2 * cost w r p))
  have h2 := mul_le_mul_of_nonneg_left (weight_compare hb hm w r)
    (show 0 ≤ 624*(m:ℝ)+40*m*|signedRate r p| by positivity)
  have h3 : b*|signedRate r p*(weight b (branch w r)-weight b w)| ≤
      40*m*|signedRate r p| * weight b w := by
    rw [abs_mul]; linarith only [h0]
  have hmul (x : ℝ) : b*|x| = |b*x| := by rw [abs_mul,abs_of_pos hp]
  rw [hmul] at hd hs h3 ⊢
  unfold alignmentBound
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hs).1,
    (abs_le.mp hs).2,(abs_le.mp h3).1,(abs_le.mp h3).2,h1,h2]

def displacement (b P : ℝ) (u v : Fin n → ℝ) := fun i =>
  b^2*(v i-u i)-P*u i*test b (info (u i))

theorem displacement_norm (P : ℝ) (hb : 4 ≤ b) {u v : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) :
    lengthOf (displacement b P u v)^2 =
    (b^2*lengthOf (fun i => v i-u i))^2 + P^2*(weight b u-1) - P*drift b u v (test b) := by
  rw [weight_identity hb hu,add_sub_cancel_left,length_sq,mul_pow,length_sq,drift,mean]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold displacement; ring

theorem displacement_weight (P : ℝ) (hb : 4 ≤ b) {u v : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) :
    P^2 * weight b u ≤ P^2 + 2*lengthOf (displacement b P u v)^2 +
    2*(b^2*lengthOf (fun i => v i-u i))^2 := by
  rw [weight_identity hb hu,mul_add,mul_one,add_assoc]
  apply add_le_add_right
  rw [length_sq,mul_pow,length_sq,mean]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold displacement
  linarith only [sq_nonneg (2*b^2*(v i-u i)-P*u i*test b (info (u i)))]

end Borrowing
