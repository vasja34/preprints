module

public import Borrowing.PolynomialSums

@[expose] public section

/-! Each matched moment saves one power of height in the count comparison. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m k j s l : ℕ} {L x : ℝ} {p r : Spectrum m}

theorem quadratic_triangle {a d b c u v w : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hb : |b| ≤ 1) (hc : 0 ≤ c) :
    d*|a*u+b*v-c*w| ≤ a*(d*|u|)+d*|v|+c*(d*|w|) := by
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hd).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (abs_add_le _ _) _) hd).trans
  simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hd (abs_nonneg v))]

def accuracy (k : ℕ) (L : ℝ) (r p : Spectrum m) (Q : ℝ) := 1 ≤ Q ∧
  ∀ j, j < k → (1+L)^(k-j)*|moment p j-moment r j| ≤ Q

variable {Q : ℝ}

theorem accuracy_symm (h : accuracy k L r p Q) : accuracy k L p r Q :=
  ⟨h.1,fun j hj => by rw [abs_sub_comm]; exact h.2 j hj⟩

theorem exact_accuracy (L : ℝ) (h : agrees l r p) : accuracy l L r p 1 :=
  ⟨le_rfl,fun j hj => by rw [h j hj,sub_self,abs_zero,mul_zero]; exact zero_le_one⟩

theorem difference_size (p r : Spectrum m) (j : ℕ) :
    |moment p j - moment r j| ≤ 2*polyBound m 0 j := by
  apply (abs_sub _ _).trans
  linarith only [moment_size p j,moment_size r j]

theorem matched_sum (k : ℕ) [NeZero k] [NeZero m] (hx : 0 ≤ x) (hx' : x ≤ L)
    (h : accuracy l L r p Q)
    (s j : ℕ) :
    height k L x ^ l * |shiftedSum k L x p s j - shiftedSum k L x r s j| ≤
      2*polyBound m s j * Q * height k L x ^ (s+j) := by
  let B := height k L x
  have hb : 1 ≤ B := height_base k hx hx'
  have hp := zero_lt_one.trans_le hb
  have hc := curve_pos k (hx.trans hx')
  have hQ := zero_lt_one.trans_le h.1
  induction s generalizing j with
  | zero =>
    rw [shifted_zero,shifted_zero,zero_add]
    by_cases hj : j < l
    · have h1 : 1 ≤ polyBound m 0 j := by
        rw [polyBound]
        exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))
          (by exact_mod_cast Nat.factorial_pos j)
      have ht : B ≤ 1+L := (height_left k hx hx').trans (by linarith)
      have hv := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ht (l-j))
        (abs_nonneg (moment p j-moment r j))).trans (h.2 j hj)
      have he' : B^l = B^j*B^(l-j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
      change B^l*_ ≤ _*B^j
      rw [he',mul_assoc,mul_comm (2*_*_)]
      exact mul_le_mul_of_nonneg_left (hv.trans
        (le_mul_of_one_le_left hQ.le (by linarith))) (by positivity)
    have ht := mul_le_mul (pow_le_pow_right₀ hb (le_of_not_gt hj)) (difference_size p r j)
      (abs_nonneg _) (by positivity)
    rw [mul_comm (2*_*_)]
    exact ht.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (mul_nonneg (by norm_num) (poly_nonneg _ _ _)) h.1) (by positivity))
  | succ s ih =>
    rw [shifted_difference]
    apply (quadratic_triangle hp.le (pow_nonneg hp.le _) (linear_bound k hx hx') hc.le).trans
    have he := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih j) hp.le) (ih (j+1)))
      (mul_le_mul_of_nonneg_left (ih (j+2)) hc.le)
    apply he.trans
    rw [polyBound,show s+1+j = s+j+1 by omega,← add_assoc s j 1,← add_assoc s j 2,
      pow_succ,pow_add _ (s+j) 2]
    have hf := mul_le_mul_of_nonneg_right (height_curve k hx hx')
      (mul_nonneg (mul_nonneg (poly_nonneg m s (j+2)) hQ.le) (pow_nonneg hp.le (s+j+1)))
    rw [pow_succ] at hf
    unfold B at *
    linarith only [hf]

def smoothed (k : ℕ) (L x : ℝ) (p : Spectrum m) := shiftedSum k L x p (2*k) 0

theorem matched_polynomial (k : ℕ) [NeZero k] [NeZero m] (hx : 0 ≤ x) (hx' : x ≤ L)
    (h : accuracy k L r p Q) :
    |smoothed k L x p-smoothed k L x r| ≤ 2*polyBound m (2*k) 0 * Q * height k L x ^ k := by
  have hp := zero_lt_one.trans_le (height_base k hx hx')
  apply le_of_mul_le_mul_left _ (pow_pos hp k)
  have hv := matched_sum k hx hx' h (2*k) 0
  rw [add_zero,two_mul k,pow_add] at hv
  unfold smoothed
  rw [two_mul k]
  linarith only [hv]

theorem smooth_point (k : ℕ) [NeZero m] (L x : ℝ) :
    smoothed k L x (purePair m) = height k L x ^ (2*k) := by
  unfold smoothed shiftedSum
  rw [sum_eq_single (0:Fin m)]
  · have he : purePair m 0 = 1 := by simp [purePair]
    simp [he]
  · intro j _ hj
    have he : purePair m j = 0 := by simp [purePair,hj]
    simp [he]
  · simp

theorem polynomial_leading (k : ℕ) [NeZero k] [NeZero m] (hx : 0 ≤ x) (hx' : x ≤ L)
    (p : Spectrum m) :
    height k L x*|smoothed k L x p-height k L x ^ (2*k)| ≤
      2*polyBound m (2*k) 0 * height k L x ^ (2*k) := by
  have h := matched_sum k hx hx' (exact_accuracy L (agrees_one (purePair m) p)) (2*k) 0
  rw [pow_one,add_zero,mul_one] at h
  nth_rw 1 [← smooth_point k (m:=m) L x]
  exact h

end Borrowing
