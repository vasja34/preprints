import Observations.Identities

/-! An existential witness, with the same input in all three positions. -/
namespace Observations.Signed
open Term Form Run

variable {V : Type} {x : Term}

/- Existential statements can see more than identities. A fixed instruction h
   expands into the same syntax using only the variable, C, pairing and bar. -/
def actionExpr (p : SheetExpr V) : Term → SheetExpr V
  | a => p
  | b => .bar p
  | c => .zero
  | u ◇ v => .pair (actionExpr p u) (actionExpr p v)

theorem interpret_action (d : Term) (X : V → Term) (p : SheetExpr V) (h : Term) :
    interpret d X (actionExpr p h) = act h (interpret d X p) := by
  induction h with
  | join _ _ ih jh => rw [actionExpr, interpret, ih, jh, join_code]
  | _ => rfl

def ScalarWitness (d h : Term) : Prop :=
  ∃ x, ¬ x ≃ₛ c ∧ law d x x ≃ₛ act h x

theorem scalar_language (d h : Term) :
    ScalarWitness d h ↔ ∃ X : Unit → Term, ¬ interpret d X (.var ()) ≃ₛ c ∧
      interpret d X (.prod (.var ()) (.var ())) ≃ₛ
        interpret d X (actionExpr (.var ()) h) := by
  constructor
  · rintro ⟨x, hx, ok⟩
    refine ⟨fun _ => x, hx, ?_⟩
    rw [interpret_action]
    exact ok
  · rintro ⟨X, hx, ok⟩
    rw [interpret_action] at ok
    exact ⟨X (), hx, ok⟩

theorem scalar_cancel (hx : ¬ x ≃ₛ c) (d h : Term) :
    law d x x ≃ₛ act h x ↔ act d x ≃ₛ h := by
  constructor
  · intro eq
    apply (faithful x hx _ _).mp
    exact (interchange _ _).trans ((nesting_action d x x).trans (eq.trans (interchange _ _)))
  · intro eq
    exact (nesting_action d x x).symm.trans (change_code eq _)

theorem scalar_witness_iff (d h : Term) :
    ScalarWitness d h ↔ ∃ x, ¬ x ≃ₛ c ∧ act d x ≃ₛ h :=
  ⟨fun ⟨x, hx, eq⟩ => ⟨x, hx, (scalar_cancel hx _ _).mp eq⟩,
   fun ⟨x, hx, eq⟩ => ⟨x, hx, (scalar_cancel hx _ _).mpr eq⟩⟩

theorem nonzero_idempotent_iff_unit (d : Term) :
    (∃ x, ¬ x ≃ₛ c ∧ law d x x ≃ₛ x) ↔ HasUnit d := by
  have test (u : Term) : UnitAt (law d) u ↔ act d u ≃ₛ a := by
    exact unit_test d u
  change ScalarWitness d a ↔ _
  rw [scalar_witness_iff]
  constructor
  · rintro ⟨x, _, eq⟩
    exact ⟨x, (test x).mpr eq⟩
  · rintro ⟨x, unit⟩
    have eq := (test x).mp unit
    exact ⟨x, fun zero => distinct_letters.2.2
      (eq.symm.trans ((change_data d zero).trans (act_neutral d))), eq⟩

end Observations.Signed
