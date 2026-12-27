module

public import SmithEntropy.Diagonal
public import SmithEntropy.Coordinates

@[expose] public section
noncomputable section

/-! Every real reserve, including a negative one, is certified or ruled out by the same pair of rows. -/

namespace SmithEntropy.Gluing

open AddSubgroup Function SmithEntropy.Flag Real
variable {I J G : Type} [AddCommGroup G] [Finite G]
variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {R : Type} [DecidableEq R] [Fintype R] {n : ℕ}
variable {u w : R → Prop} {v : Matrix R (Fin n) ℤ}
open scoped Classical
variable (g : Gluing I J G)

def Passes : Prop :=
  ∀ {R : Type} [DecidableEq R] [Fintype R] {n : ℕ} (u w : R → Prop) (v : Matrix R (Fin n) ℤ),
    Full u w v → ∃ T, BudgetPlan v (input u w (share I J)) (increment u w v (share I J)) T ∧
      (∑ i, log (g.jump u w v i)) / size I J ≤ price v (input u w (share I J)) T

omit [Nonempty I] [Nonempty J] in
theorem zero_slack : g.Passes ↔ g.Uniform 0 := by
  constructor
  · intro a R _ _ n u w v h
    simpa only [zero_mul,add_zero,g.by_steps h] using a u w v h
  · intro a R _ _ n u w v h
    simpa only [zero_mul,add_zero,g.by_steps h] using a u w v h

open Diagonal in
theorem sharp (s : ℝ) : g.Uniform s ↔ s ≤ g.reserve := by
  refine ⟨?_,g.accepts⟩
  intro a
  obtain ⟨T,h,e⟩ := a _ _ _ Diagonal.full
  rw [d_eq] at e h
  rw [forced h.2.2.1,two_rows,loss,Diagonal.order g] at e
  rw [reserve]
  change s ≤ _ - (log (Nat.card G) / size I J)/2
  push_cast at e
  linarith only [e]

theorem maximum : IsGreatest {s | g.Uniform s} g.reserve :=
  ⟨(g.sharp _).mpr le_rfl, fun s h => (g.sharp s).mp h⟩

theorem criterion : g.Passes ↔ log (Nat.card G) / size I J ≤ 2 * binEntropy (share I J) := by
  rw [g.zero_slack,g.sharp,reserve,charge]
  constructor <;> intro h <;> linarith

end SmithEntropy.Gluing
