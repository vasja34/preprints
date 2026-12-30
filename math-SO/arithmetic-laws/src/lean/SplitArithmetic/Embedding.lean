import SplitArithmetic.Norm
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Classical correspondence only after the integral laws. Either sign
of the nonzero imaginary coordinate gives the same index readings. -/
namespace SplitArithmetic
noncomputable section

def image (t : ℤ) (b : ℝ) (x : Plane) : ℂ :=
  ⟨x.1+(t:ℝ)*x.2/2,b*x.2/2⟩

theorem faithful {t : ℤ} {b : ℝ} (p : b ≠ 0) : Function.Injective (image t b) := by
  intro x y e
  have h := congrArg Complex.im e
  have l := congrArg Complex.re e
  simp only [image] at h l
  have w : (x.2 : ℝ) = y.2 := mul_left_cancel₀ p (by linarith)
  rw [w] at l
  exact Prod.ext (by exact_mod_cast (show (x.1:ℝ) = y.1 by linarith)) (by exact_mod_cast w)

theorem complex_chart {t n : ℤ} {b : ℝ} (e : b^2 = 4*n-(t:ℝ)^2) (x y : Plane) :
    image t b right = 1 ∧ image t b (x+y) = image t b x + image t b y ∧
      image t b (times t n x y) = image t b x * image t b y ∧
      (image t b x).re^2+(image t b x).im^2 = valueAt t n x ∧
      image t b (bar t x) = image t (-b) x := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Complex.ext <;> simp [image,right]
  · apply Complex.ext <;> simp [image] <;> ring
  · apply Complex.ext <;> simp [image,times]
    · linear_combination (x.2:ℝ)*y.2/4*e
    ring
  · simp only [image,valueAt]
    push_cast
    linear_combination (x.2:ℝ)^2/4*e
  apply Complex.ext <;> simp [image,bar]
  ring

theorem choices {t n : ℤ} (p : 0 < 4*n-t^2) :
    let b := Real.sqrt (4*n-(t:ℝ)^2)
    0 < b ∧ b^2 = 4*n-(t:ℝ)^2 ∧ (-b)^2 = 4*n-(t:ℝ)^2 ∧
    image t b up ≠ image t (-b) up := by
  have u : 0 < 4*n-(t:ℝ)^2 := by exact_mod_cast p
  have h := Real.sqrt_pos.mpr u
  refine ⟨h, Real.sq_sqrt u.le, by rw [neg_sq,Real.sq_sqrt u.le],?_⟩
  intro e
  have v := congrArg Complex.im e
  simp [image,up] at v
  linarith

end
end SplitArithmetic
