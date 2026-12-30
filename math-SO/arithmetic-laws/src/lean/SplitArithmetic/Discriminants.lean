import SplitArithmetic.Construct
import Mathlib.Tactic.LinearCombination

/-! The congruence includes the factor four even at even levels.
There is no need to divide by two in a residue ring. -/
namespace SplitArithmetic

def occurs (m D : ℤ) := ∃ T, permitted m T ∧ delta T = D
def squareCell (a b : ℤ) : Plane := (-b,a)

theorem cell_discriminant (a b : ℤ) :
    delta (byClass (squareCell a b) west) = -(b^2+4*a) := by
  simp only [byClass, squareCell, west, delta, det, trace]
  ring

theorem parity_square (y : ℤ) : y^2 % 2 = y % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one y with h | h <;> rw [h] <;> decide

theorem as_root (m t n : ℤ) :
    (∃ x, m ∣ poly t n x) ↔ ∃ y : ℤ, 4*m ∣ y^2 + (4*n-t^2) := by
  constructor
  · rintro ⟨x,u,h⟩
    exact ⟨2*x-t, u, by rw [← square_identity, h, mul_assoc]⟩
  rintro ⟨y,u,h⟩
  have h₁ := parity_square t
  have h₂ := parity_square y
  have k : y^2 + (4*n-t^2) = 4*(m*u) := by rw [h, mul_assoc]
  have even : 2 ∣ y+t := by omega
  obtain ⟨x,hx⟩ := even
  refine ⟨x, u, ?_⟩
  have g := square_identity t n x
  rw [show 2*x-t=y by omega, k] at g
  omega

theorem discriminant_test (m D : ℤ) :
    occurs m D ↔ ∃ y : ℤ, 4*m ∣ y^2 + D := by
  constructor
  · rintro ⟨T,p,rfl⟩
    exact (as_root _ _ _).mp (two_targets.mp ⟨T,p,rfl,rfl⟩)
  rintro ⟨y,u,h⟩
  refine ⟨byClass (squareCell (-(m*u)) y) west, ?_, ?_⟩
  · exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right m u)) _
  rw [cell_discriminant]
  linear_combination -h

theorem discriminant_at_trace (m t n : ℤ) :
    occurs m (4*n-t^2) ↔ (∃ T, permitted m T ∧ request t n T ∧ reachAll T up) := by
  rw [discriminant_test, ← as_root, ← two_targets, choose_whole]

theorem zero_empty {D : ℤ} (h : 0 < D) : ¬ occurs 0 D := by
  rw [discriminant_test]
  rintro ⟨y, hy⟩
  rw [mul_zero, zero_dvd_iff] at hy
  nlinarith [sq_nonneg y]

theorem supplies_discriminant {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : ArrayZ ι} {q : Label ι} {m : ℤ} (s : Sheet P) (c : Frame P q m) (D : ℤ) :
    occurs m D ↔ ∃ μ, Law P q μ ∧ ∃ T, μ west = act T ∧ delta T = D := by
  constructor
  · intro g
    obtain ⟨y,u,h⟩ := (discriminant_test m D).mp g
    let z := squareCell (-(m*u)) y
    have a : level m z := dvd_neg.mpr (dvd_mul_right m u)
    refine ⟨cell z, admissible_cell s c a, byClass z west, corner_multiplier _ _, ?_⟩
    dsimp only [z]
    rw [cell_discriminant]
    linear_combination -h
  rintro ⟨μ, hg, T, he, rfl⟩
  exact ⟨T, (action_test s c T).mp (he ▸ hg.fixedLeft west), rfl⟩

end SplitArithmetic
