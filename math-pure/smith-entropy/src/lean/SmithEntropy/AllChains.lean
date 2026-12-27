module

public import SmithEntropy.Reserve

@[expose] public section
noncomputable section

/-! The plan is chosen after the test, with one valid slack for all full lists. -/

namespace SmithEntropy.Gluing

open AddSubgroup Function SmithEntropy.Flag Real
variable {I J G : Type} [AddCommGroup G] [Finite G]
variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {R : Type} [DecidableEq R] [Fintype R] {n : ℕ}
variable {u w : R → Prop} {v : Matrix R (Fin n) ℤ}
open scoped Classical
variable (g : Gluing I J G)

def Uniform (s : ℝ) : Prop :=
  ∀ {R : Type} [DecidableEq R] [Fintype R] {n : ℕ} (u w : R → Prop) (v : Matrix R (Fin n) ℤ),
    Full u w v → ∃ T, BudgetPlan v (input u w (share I J)) (increment u w v (share I J)) T ∧
      g.loss u w v + s * sideRows u w ≤ price v (input u w (share I J)) T

omit [Nonempty I] [Nonempty J] in
theorem by_steps (h : Full u w v) :
    g.loss u w v = (∑ i, log (g.jump u w v i)) / size I J := by
  rw [loss,totalIndex,Nat.cast_prod,Real.log_prod]
  intro i _
  exact Nat.cast_ne_zero.mpr (g.step_pos u w v h i).ne'

theorem pay_all (h : Full u w v) (p : Order u v) (q : Order w v) :
    g.loss u w v + g.reserve * sideRows u w ≤
      price v (input u w (share I J)) (blend (share I J) p.plan q.plan) := by
  have bound : 2 * joints u w v ≤ 2 * zeros u w + sideRows u w := by
    unfold sideRows
    have := (overlap_bounds u w v h).2
    omega
  have B : (2:ℝ) * joints u w v ≤ 2 * zeros u w + sideRows u w := by exact_mod_cast bound
  have d := mul_le_mul_of_nonneg_right B g.charge_nonneg
  apply le_trans _ (paid p q h (share_range I J))
  unfold reserve
  linarith only [g.log_formula h,d]

theorem accepts {s : ℝ} (hs : s ≤ g.reserve) : g.Uniform s := by
  intro R _ _ n u w v h
  obtain ⟨p⟩ := ordered u v h.1
  obtain ⟨q⟩ := ordered w v h.2
  exact ⟨_,blended_plan p q h (share_range I J),
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) _)
      (g.pay_all h p q)⟩

end SmithEntropy.Gluing
