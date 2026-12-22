module

public import Borrowing.Detection

@[expose] public section

/-! Explicit additive converse on the whole closed simplex. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {b : ℝ}

def lowerBudget (m : ℕ) := 1584*(m:ℝ)^2 + 752*(m:ℝ)

theorem lower_budget_nonneg (m : ℕ) : 0 ≤ lowerBudget m := by unfold lowerBudget; positivity

theorem detect_scaled (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (w : Catalyst n) (r p : Spectrum m) :
    b*coefficient b*gap r p ≤
      (b+32+360*m)*(b^2*cost w r p)+9*(b^2*cost w r p)^2 + 608*m := by
  have hw := weight_ge_one hb w.unit
  have hx := mul_nonneg (sq_nonneg b) (cost_nonneg w r p)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hw)
  linarith only [detect_cost hb hn hl w r p,mul_le_mul_of_nonneg_right (control_weight hb w r) hx,
    mul_le_mul_of_nonneg_left hw (sq_nonneg (b^2*cost w r p))]

theorem detect_pi (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (w : Catalyst n) (r p : Spectrum m) :
    b*(π*gap r p - b^2*cost w r p) ≤ lowerBudget m := by
  have hp : 0 < b := by linarith
  have hg := gap_nonneg r p
  have hg' := gap_le_card r p
  have hx := mul_nonneg (sq_nonneg b) (cost_nonneg w r p)
  rcases le_total (b^2*cost w r p) (4*m) with h|h
  · have h2 := pow_le_pow_left₀ hx h 2
    have h3 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 32+360*m by positivity)
    have h4 := mul_le_mul_of_nonneg_right (coefficient_loss hb) hg
    unfold lowerBudget
    linarith only [detect_scaled hb hn hl w r p,h2,h3,h4,hg']
  · have hu : π*gap r p ≤ b^2*cost w r p :=
      (mul_le_mul pi_lt_four.le hg' hg (by norm_num)).trans h
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hu)).trans (lower_budget_nonneg m)

/-- The estimate is pointwise in the entire catalyst and both input spectra. -/
theorem entropy_lower (m n : ℕ) [NeZero n] (hl : 16 ≤ log n) (w : Catalyst n)
    (r p : Spectrum m) :
    π*gap r p - lowerBudget m/√(log n) ≤ log n * cost w r p := by
  have h0 : 0 < log n := by linarith
  have hs := sq_sqrt h0.le
  have hb : 4 ≤ √(log n) := by nlinarith [sqrt_nonneg (log n)]
  have h := detect_pi hb (Nat.pos_of_ne_zero (NeZero.ne n)) hs w r p
  rw [hs] at h
  rw [sub_le_comm,le_div_iff₀ (sqrt_pos_of_pos h0)]
  linarith only [h]

end Borrowing
