module

public import RankPrediction.Budget

@[expose] public section
noncomputable section
namespace RankPrediction

def intercept (K j s : ℝ) := K - j*s

theorem jump_interval {j b J s : ℝ} (hj : 0 ≤ j) (hJ : 0 < J) (hs : 1 < J*s)
    (jump : b - 1 < j / (2*J*s-1)) : (b-1)*s < j/J := by
  have h : 0 < 2*J*s-1 := by linarith
  rw [lt_div_iff₀ hJ]
  have h' := (lt_div_iff₀ h).mp jump
  by_cases hb : b ≤ 1
  · have hp : 0 < s := pos_of_mul_pos_right (by linarith : 0 < J*s) hJ.le
    rcases hb.eq_or_lt with e|e
    · subst b
      simp at h' ⊢
      exact h'
    · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (by linarith : b-1 < 0) hp) hJ) hj
  nlinarith [mul_pos (show 0 < b - 1 by linarith) (show 0 < J*s - 1 by linarith)]

theorem increase (K j b s t : ℝ) :
    intercept (K+b*t) (j+b) t - intercept K j s = j*(s-t) := by
  unfold intercept
  ring

theorem step_charge {j b d J s t : ℝ}
    (hj : 0 ≤ j) (hd : 0 ≤ d) (hs : 0 < s) (st : 0 ≤ t) (ts : t ≤ s)
    (go : 1 < J*s) (b_hi : b ≤ j) (b_lo : j ≤ b*(2*J*s-1)) :
    (j+b)*d ≤ 2*(J*d)*(j*(s-t)+b*t) := by
  have u : j+b ≤ 2*J*j*s := by nlinarith [mul_le_mul_of_nonneg_left go.le hj]
  have v : j+b ≤ 2*J*b*s := by linarith
  have z : (j+b)*s ≤ (2*J*(j*(s-t)+b*t))*s := by
    linarith [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr ts),
      mul_le_mul_of_nonneg_right v st]
  have h : j+b ≤ 2*J*(j*(s-t)+b*t) := le_of_mul_le_mul_right z hs
  linarith [mul_le_mul_of_nonneg_right h hd]

theorem pay_with_intercept {j b d J s t : ℝ} (K : ℝ)
    (hj : 0 ≤ j) (hd : 0 ≤ d) (hs : 0 < s) (st : 0 ≤ t) (ts : t ≤ s)
    (go : 1 < J*s) (b_hi : b ≤ j) (b_lo : j ≤ b*(2*J*s-1)) :
    (j+b)*d ≤ 2*(J*d)*((intercept (K+b*t) (j+b) t - intercept K j s)
      + ((K+b*t)-K)) := by
  rw [increase, add_sub_cancel_left]
  exact step_charge hj hd hs st ts go b_hi b_lo

theorem refine_cost (K H w : ℕ → ℝ) (n : ℕ) {D mass : ℝ} (hD : 0 ≤ D)
    (startK : 0 ≤ K 0) (startH : 0 ≤ H 0)
    (endK : K n ≤ mass) (endH : H n ≤ mass)
    (pay : ∀ j < n, w j ≤ 2*D*((H (j+1)-H j)+(K (j+1)-K j))) :
    ∑ j ∈ Finset.range n, w j ≤ 4*D*mass := by
  have bound : ∑ j ∈ Finset.range n, w j ≤
      ∑ j ∈ Finset.range n, 2*D*((H (j+1)-H j)+(K (j+1)-K j)) :=
    Finset.sum_le_sum (fun j hj => pay j (Finset.mem_range.mp hj))
  rw [←Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub,
    Finset.sum_range_sub] at bound
  have ends : (H n - H 0) + (K n - K 0) ≤ 2*mass := by linarith
  linarith [mul_le_mul_of_nonneg_left ends hD]

theorem all_factors {ι : Type*} (s : Finset ι) (price w : ι → ℝ) {D : ℝ}
    (hd : 0 ≤ D) (hw : ∑ i ∈ s, w i ≤ 1)
    (h : ∀ i ∈ s, price i ≤ 4*D*w i) : ∑ i ∈ s, price i ≤ 4*D := by
  calc
    _ ≤ ∑ i ∈ s, 4*D*w i := Finset.sum_le_sum h
    _ = 4*D*(∑ i ∈ s, w i) := by rw [Finset.mul_sum]
    _ ≤ 4*D := by nlinarith

end RankPrediction
