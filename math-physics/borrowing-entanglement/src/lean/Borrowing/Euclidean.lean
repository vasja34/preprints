module

public import Borrowing.Lists

@[expose] public section

/-! Finite real norm identities used on the two sides of the estimate. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {ι : Type*} [Fintype ι]

def lengthOf (f : ι → ℝ) := √(∑ i, f i ^ 2)

theorem length_nonneg (f : ι → ℝ) : 0 ≤ lengthOf f := sqrt_nonneg _
theorem length_sq (f : ι → ℝ) : lengthOf f ^ 2 = ∑ i, f i ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem length_scale (a : ℝ) (f : ι → ℝ) :
    lengthOf (fun i => a * f i) = |a| * lengthOf f := by
  apply (sq_eq_sq₀ (length_nonneg _) (mul_nonneg (abs_nonneg _) (length_nonneg _))).mp
  rw [length_sq,mul_pow,sq_abs,length_sq,mul_sum]
  simp only [mul_pow]

theorem length_neg (f : ι → ℝ) : lengthOf (fun i => -f i) = lengthOf f := by
  simp [lengthOf]

theorem length_add (f g : ι → ℝ) :
    lengthOf (fun i => f i + g i) ≤ lengthOf f + lengthOf g := by
  apply (sq_le_sq₀ (length_nonneg _) (add_nonneg (length_nonneg _) (length_nonneg _))).mp
  rw [length_sq,add_sq,length_sq,length_sq]
  have h : ∑ i, f i * g i ≤ lengthOf f * lengthOf g := sum_mul_le_sqrt_mul_sqrt _ _ _
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith only [h]

theorem length_sub (f g : ι → ℝ) :
    lengthOf (fun i => f i - g i) ≤ lengthOf f + lengthOf g := by
  simpa only [← sub_eq_add_neg, length_neg] using length_add f (fun i => -g i)

theorem length_cauchy (f g : ι → ℝ) :
    |∑ i, f i * g i| ≤ lengthOf f * lengthOf g := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  simpa only [sq_abs,lengthOf] using
    (sum_mul_le_sqrt_mul_sqrt univ (fun i => |f i|) (fun i => |g i|))

theorem length_bound {f : ι → ℝ} {B : ℝ} (h : ∑ i, f i^2 ≤ B) :
    lengthOf f ≤ √B := sqrt_le_sqrt h

/-- Subtract two expansions in the same coordinate before taking norms. -/
theorem common_height (f g w c : ι → ℝ) (a b : ℝ) :
    lengthOf (fun i => f i - g i) ≤ |a-b| * lengthOf c +
      lengthOf (fun i => f i-w i+a*c i) + lengthOf (fun i => g i-w i+b*c i) := by
  let e := fun i => f i-w i+a*c i
  let h := fun i => g i-w i+b*c i
  let v := fun i => (b-a)*c i
  have he : (fun i => f i-g i) = fun i => (v i + e i)-h i := by
    funext i
    unfold e h v
    ring
  rw [he,abs_sub_comm,← length_scale]
  exact (length_sub _ h).trans (add_le_add_left (length_add v e) _)

end Borrowing
