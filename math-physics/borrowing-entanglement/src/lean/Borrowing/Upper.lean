module

public import Borrowing.Residual

@[expose] public section

/-! A uniform estimate for the same explicit catalyst on both sides. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {m n : ℕ}

def gap (r p : Spectrum m) := |entropy p - entropy r|

theorem gap_nonneg (r p : Spectrum m) : 0 ≤ gap r p := abs_nonneg _

theorem gap_le_card (r p : Spectrum m) : gap r p ≤ m := by
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [entropy_nonneg r, entropy_nonneg p, entropy_le_card p, entropy_le_card r]

theorem gap_le_log [NeZero m] (r p : Spectrum m) : gap r p ≤ log m := by
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [entropy_nonneg r, entropy_nonneg p, entropy_le_log p, entropy_le_log r]

theorem gap_pure [NeZero m] (p : Spectrum m) : gap (purePair m) p = entropy p := by
  rw [gap,pure_entropy,sub_zero,abs_of_nonneg (entropy_nonneg p)]

theorem difference_length [NeZero n] (hn : 2 ≤ n) (r p : Spectrum m) :
    lengthOf (fun i => sorted (mixture n r) i - sorted (mixture n p) i) =
    √(energy n) * cost (sine n) r p := by
  have h : (fun i => sorted (mixture n r) i - sorted (mixture n p) i) =
      (fun i => √(energy n) * (branch (sine n) r i - branch (sine n) p i)) := by
    funext i
    rw [sorted_mixture hn,sorted_mixture hn,mul_sub]
  rw [h,length_scale,abs_of_nonneg (sqrt_nonneg _)]
  rfl

theorem upper_before_scaling [NeZero m] [NeZero n] (hn : 2 ≤ n) (r p : Spectrum m) :
    √(energy n) * cost (sine n) r p ≤
    gap r p * (frequency n * √(energy n)) + (6*m+2*errorBudget m) := by
  have h := common_height (sorted (mixture n r)) (sorted (mixture n p))
    (centerLine n m) (tangentLine n m) (entropy r) (entropy p)
  rw [difference_length hn,length_tangent,abs_sub_comm] at h
  change _ ≤ gap r p * √(derivativeEnergy n) + lengthOf (residue (n:=n) r) +
    lengthOf (residue (n:=n) p) at h
  linarith only [h,residue_bound (n:=n) p,residue_bound (n:=n) r,
    mul_le_mul_of_nonneg_left (derivative_scale n) (gap_nonneg r p), gap_le_card r p]

def upperBudget (m : ℕ) := 8*(6*(m:ℝ)+2*errorBudget m)

theorem upper_budget_nonneg (m : ℕ) : 0 ≤ upperBudget m := by
  unfold upperBudget errorBudget
  positivity

theorem large_rank {n : ℕ} (hl : 56 ≤ log n) : 2 ≤ n := by
  by_contra! h
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> norm_num at hl

/-- Finite upper estimate with no lower bound on the positive entries of either spectrum. -/
theorem entropy_upper (m n : ℕ) [NeZero m] [NeZero n] (hl : 56 ≤ log n)
    (r p : Spectrum m) :
    log n * cost (sine n) r p ≤ π * gap r p + upperBudget m / √(log n) := by
  have hn := large_rank hl
  have he := sqrt_pos.mpr (energy_pos hn)
  have hp : 0 < log n := by linarith
  have hf : frequency n * log n ≤ π := by linarith [freq_end n, freq_pos n]
  have ht := upper_before_scaling hn r p
  have hb := mul_le_mul_of_nonneg_left ht hp.le
  have hg := mul_le_mul_of_nonneg_right hf (mul_nonneg (gap_nonneg r p) he.le)
  have hu : 0 ≤ 6*(m:ℝ)+2*errorBudget m := by unfold errorBudget; positivity
  have hu' := mul_le_mul_of_nonneg_right (sqrt_scale hl) hu
  have h₁ : √(energy n)*(log n*cost (sine n) r p - π*gap r p) ≤
      log n*(6*(m:ℝ)+2*errorBudget m) := by linarith only [hb,hg]
  rw [← sub_le_iff_le_add', le_div_iff₀ (sqrt_pos.mpr hp)]
  apply le_of_mul_le_mul_left _ he
  unfold upperBudget
  linarith only [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (log n)),hu']

end Borrowing
