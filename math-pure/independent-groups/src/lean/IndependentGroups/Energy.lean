module

public import IndependentGroups.Payment

@[expose] public section
noncomputable section
namespace IndependentGroups


variable {ι : Type*}

theorem weighted_square (s : Finset ι) (w x : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i) (cap : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * x i)^2 ≤ ∑ i ∈ s, w i * x i ^ 2 := by
  let d := ∑ i ∈ s, w i * x i
  have h : ∑ i ∈ s, (2 * d * (w i * x i) - d^2 * w i) ≤ ∑ i ∈ s, w i * x i ^ 2 := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    nlinarith [mul_nonneg (pos i hi) (sq_nonneg (x i - d))]
  rw [Finset.sum_sub_distrib, ←Finset.mul_sum, ←Finset.mul_sum] at h
  change d^2 ≤ _
  change 2*d*d - d^2 * _ ≤ _ at h
  linarith [mul_le_mul_of_nonneg_left cap (sq_nonneg d)]

theorem chain_bound (s : Finset ι) (w H x : ι → ℝ)
    {D : ℝ} (hd : 0 < D) (pos : ∀ i ∈ s, 0 ≤ w i)
    (cap : ∑ i ∈ s, w i ≤ 1) (step : ∀ i ∈ s, D*w i ≤ H i)
    (unit : ∑ i ∈ s, H i * x i ^ 2 ≤ 1) :
    (∑ i ∈ s, w i * max (x i) 0)^2 ≤ 1/D := by
  refine (weighted_square s w (fun i => max (x i) 0) pos cap).trans ?_
  rw [le_div_iff₀ hd, Finset.sum_mul]
  apply le_trans _ unit
  refine Finset.sum_le_sum (fun i hi => ?_)
  have a := mul_le_mul_of_nonneg_right (step i hi) (sq_nonneg (x i))
  rcases le_total 0 (x i) with h|h
  · rw [max_eq_left h]
    linarith
  · rw [max_eq_right h]
    have b := mul_nonneg (le_trans (mul_nonneg hd.le (pos i hi)) (step i hi)) (sq_nonneg (x i))
    simpa using b

theorem atom_energy (s : Finset ι) (w z y : ι → ℝ) {p T : ℝ}
    (mass : ∑ i ∈ s, w i = 1) (pos : ∀ i ∈ s, 0 ≤ w i)
    (hp : 0 < p) (hz : ∀ i ∈ s, z i ∈ Set.Icc (0:ℝ) 1)
    (prob : ∑ i ∈ s, w i * z i = p)
    (mean : ∑ i ∈ s, w i * y i = 0)
    (variance : ∑ i ∈ s, w i * y i ^ 2 = T)
    (tilt : ∑ i ∈ s, w i * z i * y i = p*T) : p*(1+T) ≤ 1 := by
  have h : (∑ i ∈ s, (2*p*(w i*z i)+2*p*(w i*z i*y i))) ≤
      ∑ i ∈ s, (w i*z i+p^2*w i+2*p^2*(w i*y i)+p^2*(w i*y i^2)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have u := hz i hi
    have a := mul_nonneg (pos i hi) (sq_nonneg (z i-p-p*y i))
    have b := mul_nonneg (pos i hi) (mul_nonneg u.1 (sub_nonneg.mpr u.2))
    linarith
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum, prob, variance, mass, mean, tilt] at h
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem message_energy (s : Finset ι) (p T : ι → ℝ)
    (mass : ∑ i ∈ s, p i = 1) (bound : ∀ i ∈ s, p i * (1+T i) ≤ 1) :
    ∑ i ∈ s, p i * T i ≤ (s.card : ℝ) - 1 := by
  have h := Finset.sum_le_sum bound
  simp only [mul_add,mul_one,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mass] at h
  linarith

theorem bits_bound (s : Finset ι) (p T K : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ p i) (mass : ∑ i ∈ s, p i = 1)
    (bound : ∀ i ∈ s, p i * (1+T i) ≤ 1)
    (binary : ∀ i ∈ s, K i ≤ Real.log 2 * T i) :
    ∑ i ∈ s, p i * K i ≤ Real.log 2 * ((s.card : ℝ)-1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (message_energy s p T mass bound)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (binary i hi) (pos i hi)

end IndependentGroups
