module

public import FourChannels.Readout

@[expose] public section
noncomputable section

namespace FourChannels
open Kind Matrix

/-- The first argument acts last. -/
def after : Kind → Kind → Kind
  | identity, e => e
  | dephase, identity | dephase, dephase => dephase
  | dephase, mixed | dephase, uniform => mixed
  | mixed, _ => mixed
  | uniform, _ => uniform

theorem composition_laws :
    (∀ a b c, after (after a b) c = after a (after b c)) ∧
    (∀ a, after identity a = a ∧ after a identity = a ∧ after a a = a) ∧
    after uniform mixed ≠ after mixed uniform := by decide

theorem composition {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (a b : Kind) (X : Matrix D D ℂ) :
    operate (standard D a) (operate (standard D b) X) = operate (standard D (after a b)) X := by
  have h := (tp_iff_trace _).mp (standard_channel (D := D) b).trace X
  cases a
  · exact (action_formulas _).1
  · rw [(action_formulas _).2.1]
    cases b
    · rw [(action_formulas X).1]
      exact (action_formulas X).2.1.symm
    · simp [after,(action_formulas X).2.1]
    · rw [after,(action_formulas X).2.2.1]
      ext i j : 1
      by_cases e : i = j <;> simp [e]
    · rw [after,(action_formulas X).2.2.2,(action_formulas X).2.2.1]
      ext i j : 1
      by_cases e : i = j <;> simp [e]
  · rw [after,(action_formulas _).2.2.1,h,(action_formulas X).2.2.1]
  · rw [after,(action_formulas _).2.2.2,h,(action_formulas X).2.2.2]

end FourChannels
