module

public import Borrowing.Harmonic

@[expose] public section

/-! The total cost of the predicted derivative and the sample normalization. -/
noncomputable section
namespace Borrowing
open Finset Real

def derivativeEnergy (n : ℕ) :=
  ∑ i ∈ range n, (slope (frequency n) (rankT i))^2/rankX i

theorem energy_sum (n : ℕ) :
    energy n = ∑ i ∈ range n, (wave (frequency n) (rankT i))^2/rankX i := by
  rw [energy, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change (wave (frequency n) (rankT i.val)/√(rankX i.val))^2 = _
  rw [div_pow,sq_sqrt (rank_pos i.val).le]

theorem cosine_energy (n : ℕ) :
    derivativeEnergy n - (frequency n)^2 * energy n ≤ 28 := by
  rw [derivativeEnergy, energy_sum, mul_sum, ← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (cosine_sum n)
  apply sum_congr rfl
  intro i _
  unfold slope wave
  rw [mul_assoc (2:ℝ) (frequency n), cos_two_mul']
  have := freq_pos n
  field_simp

theorem total_energy (n : ℕ) :
    log n ≤ derivativeEnergy n + (frequency n)^2 * energy n := by
  rw [derivativeEnergy, energy_sum, mul_sum, ← sum_add_distrib]
  refine (harmonic_lower n).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro i _
  unfold slope wave
  have ha := freq_pos n
  have hx := rank_pos i
  field_simp
  nlinarith only [sin_sq_add_cos_sq (frequency n*(rankT i+2))]

theorem energy_scale {n : ℕ} (hl : 56 ≤ log n) : (log n)^3 ≤ 64*energy n := by
  have h1 := cosine_energy n
  have h2 := total_energy n
  have h0 := freq_pos n
  have hp : frequency n * log n ≤ 4 := by linarith [freq_end n,pi_lt_four]
  have hs := pow_le_pow_left₀ (mul_nonneg h0.le (log_natCast_nonneg n)) hp 2
  have he : 0 ≤ energy n := sum_nonneg fun _ _ => sq_nonneg _
  have hu : log n ≤ 4*(frequency n)^2*energy n := by linarith
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (log n)),
    mul_le_mul_of_nonneg_right hs he]

theorem sqrt_scale {n : ℕ} (hl : 56 ≤ log n) :
    log n * √(log n) ≤ 8 * √(energy n) := by
  have he : 0 ≤ energy n := sum_nonneg fun _ _ => sq_nonneg _
  have ht := log_natCast_nonneg n
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt ht,sq_sqrt he]
  linarith only [energy_scale hl]

theorem derivative_scale (n : ℕ) :
    √(derivativeEnergy n) ≤ frequency n * √(energy n) + 6 := by
  have he : 0 ≤ energy n := sum_nonneg fun _ _ => sq_nonneg _
  have hp := freq_pos n
  have hc : 0 ≤ derivativeEnergy n :=
    sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (rank_pos i).le
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt hc, add_sq, mul_pow, sq_sqrt he]
  linarith only [cosine_energy n, mul_nonneg hp.le (sqrt_nonneg (energy n))]

end Borrowing
