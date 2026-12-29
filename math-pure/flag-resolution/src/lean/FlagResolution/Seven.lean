module

public import FlagResolution.Deck
public import Mathlib.Tactic.FinCases

/-! # Nonnegative weights for four regular rows and three exceptional rows -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window

def size : Fin 7 → ℕ := ![2,2,4,4,4,4,6]

def row : Fin 7 → Data :=
  ![regular 0,regular (1/2),regular (1/4),exceptional,exceptional.turn,
    exceptional.turn.turn,regular (1/6)]

def weight (h v : ℝ) : Fin 7 → ℝ :=
  ![2*Q (3*h),2*(m₀ h-m₁ h-m₂ h+v),4*(m₁ h-2*m₂ h+v),
    4*(m₂ h-v),4*(m₂ h-v),4*(m₂ h-v),6*v]

theorem seven (K : Type) [Field K] {h : ℝ} (hp : 0 < h) (j : Fin 7) :
    realizes K h (size j) (row j) := by
  fin_cases j
  · exact basic K hp (by decide : 0 < 1) (by decide : 1 ≤ 1) (u := 0)
      le_rfl (by norm_num) (by norm_num)
  · exact basic K hp (by decide : 0 < 1) (by decide : 0 ≤ 1) (u := 1/2)
      (by norm_num) le_rfl (by norm_num)
  · exact basic K hp (by decide : 0 < 2) (by decide : 1 ≤ 2) (u := 1/4)
      (by norm_num) (by norm_num) (by norm_num)
  · exact Cross.realize K hp
  · exact (Cross.realize K hp).turn
  · exact (Cross.realize K hp).turn.turn
  · exact basic K hp (by decide : 0 < 3) (by decide : 2 ≤ 3) (u := 1/6)
      (by norm_num) (by norm_num) (by norm_num)

theorem small (j : Fin 7) : size j = 2 ∨ size j = 4 ∨ size j = 6 := by
  fin_cases j <;> decide

variable {h v : ℝ}

theorem weight_nn (l : floor6 h ≤ v) (t : v ≤ m₂ h) (j : Fin 7) : 0 ≤ weight h v j := by
  rw [floor6,max_le_iff,max_le_iff] at l
  fin_cases j <;> simp [weight] <;> linarith [gaussian_pos (3*h)]

theorem weight_sum (h v : ℝ) : ∑ j, weight h v j = 1 := by
  rw [Fin.sum_univ_seven]
  simp [weight,m₀,m₁,m₂]
  ring

theorem weighted_cost (h v : ℝ) :
    (∑ j, weight h v j * (if 4 ≤ size j then (1:ℝ) else 0)) = frontier4 h v ∧
    (∑ j, weight h v j * (if 6 ≤ size j then (1:ℝ) else 0)) = 6*v := by
  simp only [Fin.sum_univ_seven]
  norm_num [weight,size,frontier4]
  ring

theorem supported_regular {j : Fin 7} (p : 0 < weight h (m₂ h) j) :
    ∃ u, row j = regular u := by
  fin_cases j
  · exact ⟨0,rfl⟩
  · exact ⟨1/2,rfl⟩
  · exact ⟨1/4,rfl⟩
  · simp [weight] at p
  · simp [weight] at p
  · simp [weight] at p
  · exact ⟨1/6,rfl⟩

end FlagResolution.Window
