module

public import Borrowing.Freezing

@[expose] public section

/-! A finite bound for the change of the test average in terms of distance. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {b : ℝ}

theorem linear_term (hb : 4 ≤ b) {u : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) (v : Fin n → ℝ) :
    2*|∑ i, u i * test b (info (u i)) * v i| ≤ weight b u * lengthOf v := by
  let f := fun i => u i * test b (info (u i))
  have hf : lengthOf f ^ 2 = mean u (fun x => test b x ^ 2) := by
    rw [length_sq]
    simp only [f,mean,mul_pow]
  have hv : 2*lengthOf f ≤ weight b u := by
    rw [weight_identity hb hu,← hf]
    nlinarith [sq_nonneg (lengthOf f-1)]
  linarith only [length_cauchy f v,mul_le_mul_of_nonneg_right hv (length_nonneg v)]

theorem secant_term (hb : 4 ≤ b) {u : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) (v : Fin n → ℝ) :
    ∑ i, u i * secant b (info (u i)) * |v i| ≤ weight b u * lengthOf v := by
  let f := fun i => u i*secant b (info (u i))
  have hf : lengthOf f ^ 2 = weight b u := by
    rw [length_sq]
    simp only [f,weight,mean,mul_pow]
  have hv : lengthOf f ≤ weight b u := by nlinarith [weight_ge_one hb hu]
  have h := (le_abs_self _).trans (length_cauchy f (fun i => |v i|))
  have ha : lengthOf (fun i => |v i|) = lengthOf v := by simp only [lengthOf,sq_abs]
  rw [ha] at h
  exact h.trans (mul_le_mul_of_nonneg_right hv (length_nonneg v))

theorem mean_freeze (hb : 4 ≤ b) {u v : Fin n → ℝ} (hu : ∑ i, u i^2 = 1)
    (hv : ∑ i, v i^2 = 1) (hu' : ∀ i, 0 ≤ u i) (hv' : ∀ i, 0 ≤ v i) :
    b*|mean v (test b)-mean u (test b)| ≤
      (b+32)*lengthOf (fun i => v i-u i)*weight b u + 9*b^2*lengthOf (fun i => v i-u i)^2 := by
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
  have hb' := linear_term hb hu t
  have hc := abs_sub_abs_le_abs_sub (mean v (test b)-mean u (test b))
    (2*∑ i, u i*test b (info (u i))*t i)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hc
  change _ ≤ (b+32)*lengthOf t*weight b u + 9*b^2*lengthOf t^2
  linarith only [ha,mul_le_mul_of_nonneg_left hc hp.le,mul_le_mul_of_nonneg_left hb' hp.le]

theorem freeze (hb : 4 ≤ b) (w : Catalyst n) (r p : Spectrum m) :
    b*|mean (branch w p) (test b)-mean (branch w r) (test b)| ≤
      (b+32)*cost w r p*weight b (branch w r) + 9*b^2*cost w r p^2 := by
  rw [cost_symm]
  exact mean_freeze hb (branch_unit w r) (branch_unit w p) (branch_nonneg w r) (branch_nonneg w p)

end Borrowing
