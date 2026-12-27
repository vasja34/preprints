module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Compare a whole list of cuts against one and the same subspace.
Only modularity and monotonicity enter the two basic estimates. -/
namespace FieldView
noncomputable section
open Finset

structure Rank (E : Type*) [Lattice E] [BoundedOrder E] where
  d : E → ℝ
  zero : d ⊥ = 0
  one : d ⊤ = 1
  mono : Monotone d
  valuation : ∀ a b, d (a ⊔ b) + d (a ⊓ b) = d a + d b

variable {E ι : Type*} [Lattice E] [BoundedOrder E] (r : Rank E)

theorem cover (F : ι → E) (H : E) (s : Finset ι) :
    r.d (s.sup F) ≤ r.d H + ∑ i ∈ s, (r.d (F i) - r.d (F i ⊓ H)) := by
  classical
  have step : r.d (s.sup F ⊔ H) ≤ r.d H + ∑ i ∈ s, (r.d (F i) - r.d (F i ⊓ H)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [sup_insert, sup_assoc, sum_insert ha]
      have h := r.mono (show F a ⊓ H ≤ F a ⊓ (t.sup F ⊔ H) from
        inf_le_inf_left _ le_sup_right)
      linarith [r.valuation (F a) (t.sup F ⊔ H)]
  exact (r.mono le_sup_left).trans step

theorem core (F : ι → E) (H : E) (s : Finset ι) :
    r.d H - ∑ i ∈ s, (r.d H - r.d (F i ⊓ H)) ≤ r.d (s.inf F) := by
  classical
  have step : r.d H - ∑ i ∈ s, (r.d H - r.d (F i ⊓ H)) ≤ r.d (s.inf F ⊓ H) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [inf_insert, inf_assoc, sum_insert ha]
      have h := r.mono (show (F a ⊓ H) ⊔ (t.inf F ⊓ H) ≤ H from
        sup_le inf_le_right inf_le_right)
      have id := r.valuation (F a ⊓ H) (t.inf F ⊓ H)
      rw [inf_assoc, inf_eq_right.mpr (inf_le_right : t.inf F ⊓ H ≤ H)] at id
      linarith
  exact step.trans (r.mono inf_le_left)

theorem cap (F : ι → E) (H : E) (s : Finset ι) {b : ℝ}
    (h : ∀ i ∈ s, r.d (F i) - r.d (F i ⊓ H) ≤ b) :
    r.d (s.sup F) ≤ r.d H + s.card * b := by
  refine (cover r F H s).trans (add_le_add le_rfl ?_)
  simpa using (Finset.sum_le_sum h)

theorem floor_bound (F : ι → E) (H : E) (s : Finset ι) {b : ℝ}
    (h : ∀ i ∈ s, r.d H - r.d (F i ⊓ H) ≤ b) :
    r.d H - s.card * b ≤ r.d (s.inf F) := by
  refine le_trans (sub_le_sub_left ?_ _) (core r F H s)
  simpa using (Finset.sum_le_sum h)

theorem row_sum (U V : E) : r.d (U ⊔ V) = r.d U + r.d V - r.d (U ⊓ V) :=
  eq_sub_of_add_eq (r.valuation U V)

def missing (A B X : E) := r.d X - r.d (X ⊓ A) - r.d (X ⊓ B)

theorem missing_size (A B X : E) (h : A ⊓ B = ⊥) :
    missing r A B X = r.d X - r.d (X ⊓ A ⊔ X ⊓ B) := by
  have t : X ⊓ A ⊓ (X ⊓ B) = ⊥ := by
    apply le_bot_iff.mp
    calc
      _ ≤ A ⊓ B := inf_le_inf inf_le_right inf_le_right
      _ = ⊥ := h
  rw [row_sum r, t, r.zero]
  unfold missing
  ring

theorem missing_pos (A B X : E) (h : A ⊓ B = ⊥) : 0 ≤ missing r A B X := by
  rw [missing_size r A B X h]
  exact sub_nonneg.mpr (r.mono (sup_le inf_le_left inf_le_left))

theorem increment (A : E) {X Y : E} (h : X ≤ Y) :
    0 ≤ r.d (Y ⊓ A) - r.d (X ⊓ A) ∧ r.d (Y ⊓ A) - r.d (X ⊓ A) ≤ r.d Y - r.d X := by
  have ov : X ⊓ (Y ⊓ A) = X ⊓ A := by rw [← inf_assoc, inf_eq_left.mpr h]
  have up := r.mono (show X ⊔ (Y ⊓ A) ≤ Y from sup_le h inf_le_left)
  rw [row_sum r, ov] at up
  exact ⟨sub_nonneg.mpr (r.mono (inf_le_inf_right _ h)), by linarith⟩

theorem survivor (L N : E) : r.d (L ⊔ N) - r.d N = r.d L - r.d (L ⊓ N) := by
  linarith [r.valuation L N]

theorem survivor_zero {L N : E} (h : L ≤ N) : r.d (L ⊔ N) - r.d N = 0 := by
  rw [sup_eq_right.mpr h, sub_self]

theorem survivor_full {L N : E} (h : L ⊓ N = ⊥) : r.d (L ⊔ N) - r.d N = r.d L := by
  rw [survivor r, h, r.zero, sub_zero]

end
end FieldView
