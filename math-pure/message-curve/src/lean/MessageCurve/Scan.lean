module

public import MessageCurve.Diamond

@[expose] public section
noncomputable section
namespace MessageCurve

theorem high_gap (r t d : ℝ) (pos : 0 ≤ d) (above : t+d ≤ r) :
    charge r (t-d)-2*charge r t + charge r (t+d) = 2*d^2 := by
  unfold charge headHeight footHeight
  rw [ite_eq_left above,ite_eq_left above,ite_eq_left (by linarith : t ≤ r),
      ite_eq_left (by linarith : t ≤ r),ite_eq_left (by linarith : t-d ≤ r),ite_eq_left (by linarith : t-d ≤ r)]
  ring

theorem low_gap (r t d : ℝ) (pos : 0 ≤ d) (below : r < t-d) :
    charge r (t-d)-2*charge r t + charge r (t+d) = d^2 := by
  unfold charge headHeight footHeight
  rw [ite_eq_right (not_le.mpr below),ite_eq_right (not_le.mpr below),
    ite_eq_right (by linarith : ¬ t ≤ r),ite_eq_right (by linarith : ¬ t ≤ r),
    ite_eq_right (by linarith : ¬ t+d ≤ r),ite_eq_right (by linarith : ¬ t+d ≤ r)]
  ring

variable {ι : Type*}

def response (s : Finset ι) (r : ι → ℝ) (t : ℝ) := ∑ i ∈ s, charge (r i) t

theorem recover_count (s : Finset ι) (r : ι → ℝ) (t d : ℝ)
    (pos : 0 < d) (gap : ∀ i ∈ s, r i < t-d ∨ t+d ≤ r i) :
    (response s r (t-d) - 2 * response s r t + response s r (t+d))/d^2 - s.card =
    ((s.filter fun i => t < r i).card : ℝ) := by
  have e : response s r (t-d) - 2 * response s r t + response s r (t+d) =
      ∑ i ∈ s, ((1 + if t < r i then 1 else 0) * d^2) := by
    unfold response
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rcases gap i hi with h|h
    · rw [low_gap (r i) t d pos.le h,ite_eq_right (by linarith : ¬t < r i)]
      ring
    · rw [high_gap (r i) t d pos.le h,ite_eq_left (by linarith : t < r i)]
      ring
  rw [e,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.sum_filter]
  simp [pos.ne']

theorem zero_gap (j k : ℕ) (u : ℝ) (hp : 0 < u) :
    (k:ℝ)*u < j*u + 2*(u/4) - u/4 ∨ j*u+2*(u/4)+u/4 ≤ k*u := by
  by_cases h : k ≤ j
  · left
    have h' : (k:ℝ) ≤ j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hp.le]
  · right
    have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    nlinarith [mul_le_mul_of_nonneg_right h' hp.le]

theorem tolerance (d u v w : ℝ) (pos : 0 < d)
    (a : |u| ≤ d^2/200) (b : |v| ≤ d^2/200) (c : |w| ≤ d^2/200) :
    |(u-2*v+w)/(d/4)^2| < 1/2 := by
  rw [abs_div,abs_of_pos (by positivity : 0 < (d/4)^2),div_lt_iff₀ (by positivity)]
  rw [abs_le] at a b c
  rw [abs_lt]
  constructor <;> nlinarith [sq_pos_of_pos pos]

theorem square_precision (x y u b : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xu : x ≤ u) (yu : y ≤ u) (e : |x-y| ≤ b) :
    |x^2-y^2| ≤ 2*u*b := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ x+y)]
  exact mul_le_mul (by linarith) e (abs_nonneg _) (by linarith)

end MessageCurve
