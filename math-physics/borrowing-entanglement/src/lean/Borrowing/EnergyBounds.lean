module

public import Borrowing.Energy
public import Borrowing.HarmonicUpper

@[expose] public section

/-! Two-sided bounds on the sine normalization. -/
noncomputable section
namespace Borrowing
open Real Finset

theorem cosine_both (n : ℕ) :
    |derivativeEnergy n - (frequency n)^2 * energy n| ≤ 28 := by
  refine abs_le.mpr ⟨?_,cosine_energy n⟩
  rw [derivativeEnergy, energy_sum, mul_sum, ← sum_sub_distrib]
  refine (cosine_sum_lower n).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro i _
  unfold slope wave
  rw [mul_assoc (2:ℝ) (frequency n), cos_two_mul']
  have := freq_pos n
  field_simp

theorem total_both (n : ℕ) :
    log n ≤ derivativeEnergy n + (frequency n)^2 * energy n ∧
    derivativeEnergy n + (frequency n)^2 * energy n ≤ log n + 1 := by
  refine ⟨total_energy n,?_⟩
  rw [derivativeEnergy, energy_sum, mul_sum, ← sum_add_distrib,add_comm (log _)]
  refine (le_of_eq ?_).trans (harmonic_upper n)
  apply sum_congr rfl
  intro i _
  unfold slope wave
  have ha := freq_pos n
  have hx := rank_pos i
  field_simp
  nlinarith only [sin_sq_add_cos_sq (frequency n*(rankT i+2))]

theorem sine_energy_upper (n : ℕ) : energy n ≤ (log n+2)^3 := by
  have hl := log_natCast_nonneg n
  have hp : 1 ≤ frequency n*(log n+2) := by rw [freq_end]; linarith [pi_gt_three]
  have hd : 0 ≤ derivativeEnergy n := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (rank_pos i).le
  have he : 0 ≤ energy n := sum_nonneg fun i _ => sq_nonneg _
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hp 2) he
  have hx := mul_le_mul_of_nonneg_right (total_both n).2 (sq_nonneg (log n+2))
  linarith only [hv,hx,mul_nonneg hd (sq_nonneg (log n+2)),sq_nonneg (log n+2)]

end Borrowing
