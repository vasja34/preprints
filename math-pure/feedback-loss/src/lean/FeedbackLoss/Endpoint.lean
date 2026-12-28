module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace FeedbackLoss

theorem half_sign (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (two : s = 1 ∨ s = -1) :
    |a-s*b| = a+b-2*(if s = 1 then min a b else 0) := by
  rcases two with rfl | rfl
  · simp only [one_mul, ite_true]
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  · norm_num [abs_of_nonneg (add_nonneg ha hb)]

theorem signed_cancel (u v : ℝ) :
    (u/(u+v))*v + (v/(u+v))*(-u) = 0 := by ring

theorem branch_density (u v p q f : ℝ) (hu : 0 < u) (hv : 0 < v)
    (mass : p+q=f) (moment : p*v=q*u) :
    p = f*u/(u+v) ∧ q = f*v/(u+v) := by
  have d : 0 < u+v := by positivity
  constructor <;> apply (eq_div_iff d.ne').mpr <;> rw [← mass] <;> linarith

theorem sign_minorant (a b p r l s : ℝ) (hb : 0 ≤ b)
    (half : l ≤ 1/2) (low : r ≤ l*b-p) (high : r ≤ a-l*b-p)
    (two : s = 1 ∨ s = -1) :
    p + r + l*s*b ≤ if s = 1 then min a b else 0 := by
  rcases two with rfl | rfl
  · simp only [ite_true, mul_one]
    apply le_min
    · linarith
    · linarith [mul_le_mul_of_nonneg_right half hb]
  · norm_num
    linarith

theorem tail_contact (a b p : ℝ) (h : b ≤ a) :
    p + (b/2-p) + (1/2:ℝ)*b = min a b ∧ p + (b/2-p) - (1/2:ℝ)*b = 0 := by
  rw [min_eq_right h]
  constructor <;> ring

theorem contact_slopes (u v b : ℝ) (positive : 0 < u + v) :
    b/(u+v)-u/(u+v) = (b-u)/(u+v) ∧
    1-b/(u+v)-u/(u+v) = (v-b)/(u+v) := by
  constructor <;> field_simp
  ring

theorem half_price (a b s charge : ℝ) (total : s = charge + (a-b)/2) :
    a+a-2*s = a+b-2*charge := by linarith

theorem bin_estimate (x y z : ℝ) (first : x < 44/1000)
    (second : y < 60/1000) (sum : 1571/1000 < z) :
    134/100 < z - 2*(x+y) := by linarith

theorem crossing_mass (a b c m : ℝ) (p : a < 902/10000) (q : 36/10000 < b)
    (r : c < 4/100000) (h : 1/2 - 2*(a-b+c) ≤ m) :
    3267/10000 < m := by linarith

theorem crossing_negative (v w m : ℝ) (density : v < 399/1000)
    (mass : 3267/10000 < m) (step : 123/100*m ≤ w) : v-w < 0 := by linarith

theorem interior_distance (d c t D : ℝ) (ct : 0 < c) (st : 0 < t)
    (bound : d ≤ c-t/c) (x : c < D) : d < D := by
  linarith [div_pos st ct]

theorem scaled_noise (a b r z : ℝ) (pos : 0 ≤ r) :
    |(r*a+z)-(r*b+z)| = r*|a-b| := by
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg pos]

end FeedbackLoss
