module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace FeedbackLoss

variable {ι : Type*} [Fintype ι]

theorem layer_exact (y z : ℝ) (b : ℝ) (sign : b = 0 ∨ b = 1) :
    y * ((if z < y then 1 else 0) - b) =
      z * ((if z < y then 1 else 0) - b) +
        |y-z| * |(if z < y then (1:ℝ) else 0) - b| := by
  rcases sign with rfl | rfl <;> split_ifs with h
  all_goals
    first | rw [abs_of_nonneg (show 0 ≤ y-z by linarith)]
          | rw [abs_of_nonpos (show y-z ≤ 0 by linarith)]
    norm_num
  ring

theorem sorted_loss (k w r y : ι → ℝ) (positive : ∀ i, 0 ≤ w i)
    (t : ℝ) (price : ℝ)
    (layer : ∑ i, w i * (k i * r i) ≤ price)
    (truncate : ∀ i, (t - k i) * r i ≤ y i) :
    t * (∑ i, w i * r i) - (∑ i, w i * y i) ≤ price := by
  apply le_trans _ layer
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (truncate i) (positive i)]

theorem exchange_identity (F r : ℝ) (hF : 0 < F) :
    (r/(2*F))*r - F*(r/(2*F))^2 = r^2/(4*F) ∧
      F*(r/(2*F))^2 = r^2/(4*F) := by
  constructor <;> field_simp <;> ring

theorem adjustable_loss (F J K r R : ℝ) (p : 0 ≤ r) (strict : r < R)
    (deficit : J < F) (sort : (r/R)*J+(1-r/R)*F ≤ K) : J < K := by
  have t : r/R < 1 := (div_lt_one (by linarith : 0 < R)).mpr strict
  linarith [mul_pos (sub_pos.mpr t) (sub_pos.mpr deficit)]

theorem clipped_error (a b j R r : ℝ) (pa : 0 < a) (pb : 0 < b)
    (small : 0 ≤ r) (lt : r ≤ R)
    (charge : (a*R/(2*b))*R - (b/a)*(a*R/(2*b))^2 ≤ j) :
    a*r^2/(4*b) ≤ j := by
  apply le_trans _ charge
  field_simp
  nlinarith [mul_nonneg pa.le (sub_nonneg.mpr (pow_le_pow_left₀ small lt 2))]

theorem pair_obstruction (E M : ℝ) (det : E = 1) (cal : M = 1/3)
    (jensen : E ≤ M) : False := by linarith

theorem distance_norm (w t y : ℝ) :
    (y-w)^2/2 - (y-t)^2/2 = y*(t-w)+(w^2-t^2)/2 := by ring

theorem two_moment (a f s : ℝ) (rule : 4*f=s+a/2) :
    1 + 2*a*(s-4*f) + a^2 = 1 := by rw [rule]; ring

theorem limit_support (a b w c d : ℝ) (pos : 0 ≤ c) (disp : d ≤ w)
    (bound : a ≤ 2*b - 2*c*w + c^2) : (a + 2*c*d - c^2)/2 ≤ b := by
  linarith [mul_le_mul_of_nonneg_left disp pos]

theorem fixed_coefficient (n F d : ℝ) (n0 : 0 < n) (f0 : 0 < F) :
    n * ((d/n)^2/(4*F)) = d^2/(4*n*F) := by field_simp

end FeedbackLoss
