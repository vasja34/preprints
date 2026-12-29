module

public import CommonBounds.Prices
public import CommonBounds.Rigidity

/-! # Stability as the ceiling moves -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {q r : ℝ → ℝ} {x y ε : ℝ} {F : Sheet}

theorem Tent.stable_row (h : Tent r) (l : 0 ≤ ε)
    (s : ∀ ⦃t⦄, UnitPt t → inputDiagonal q t ≤ inputDiagonal r t+ε)
    (c : BelowDiag (inputDiagonal q) F) (i : UnitPt x) (j : UnitPt y) (e : x ≤ y) :
    F x y ≤ commonBound r x y+ε := by
  obtain ⟨B,b,u⟩ := h.exact_top i j e
  apply sub_le_iff_le_add.mp
  apply le_trans _ ((convex_ceiling h).2.1 b i j)
  rw [u]
  apply (h.interval_top i j e).mpr
  refine ⟨(sub_le_self _ l).trans (c.1.le_x i j),?_⟩
  intro t a g
  have d := s ⟨i.1.trans a,g.trans j.2⟩
  unfold inputDiagonal at d
  linarith only [diagonal_step c i j a g,d]

theorem ceiling_stability (f : Tent q) (h : Tent r) (l : 0 ≤ ε)
    (s : ∀ ⦃t⦄, UnitPt t → inputDiagonal q t ≤ inputDiagonal r t+ε) :
    Under (commonBound q) (addOffset (commonBound r) ε) := by
  apply f.least_separate.2.2 (both_offset (convex_ceiling h).1.bend ε)
  intro C c u v i j
  rcases le_total u v with e|e
  · exact h.stable_row l s c i j e
  rw [addOffset,h.symmetry i j]
  exact h.stable_row l s c.flip j i e

theorem full_slope (h : Tent q) (m : Initial q 1) (i : UnitPt x) (j : UnitPt y) :
    commonBound q x y = min x y := by
  have f : Track (fun t => t) :=
    ⟨rfl,fun _ _ _ a _ => a,fun _ _ _ _ _ => by simp⟩
  have v := f.obeys (d:=inputDiagonal q) (fun t a => (one_mul t).ge.trans (h.initial_floor m a))
    (fun t a => by unfold inputDiagonal; linarith only [h.edge a])
  have c := convex_ceiling h
  have u := c.2.1 v i j
  unfold draw at u
  rw [sub_self,zero_add,max_eq_left (sub_nonpos.mpr j.2),add_zero] at u
  exact le_antisymm (le_min (c.1.le_x i j) (c.1.le_y i j)) u

end CommonBounds
