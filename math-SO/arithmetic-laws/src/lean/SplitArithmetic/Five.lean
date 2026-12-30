import SplitArithmetic.Rules
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The order of the names is a, b, c, o, f. -/
namespace SplitArithmetic.Five
open Matrix

def rules : Fin 5 → Fin 5 × Fin 5 := ![(0,3),(1,3),(2,3),(0,4),(1,2)]
def labels : Fin 5 → Plane := ![(-1,-2),(1,1),(0,1),(0,0),(1,2)]
def price : Fin 5 → ℤ := ![-3,0,0,-1,2]
abbrev child := fork rules
abbrev q := weights labels

theorem reach : Sheet child := by
  apply closure
  intro S h j
  have a : S 0 → S 0 ∧ S 3 := h 0
  have b : S 1 → S 1 ∧ S 3 := h 1
  have c : S 2 → S 2 ∧ S 3 := h 2
  have o : S 3 → S 0 ∧ S 4 := h 3
  have f : S 4 → S 1 ∧ S 2 := h 4
  have mid : S 3 := by
    obtain ⟨i, hi⟩ := j
    fin_cases i
    · exact (a hi).2
    · exact (b hi).2
    · exact (c hi).2
    · exact hi
    · exact (b (f hi).1).2
  intro k
  fin_cases k
  · exact (o mid).1
  · exact (f (o mid).2).1
  · exact (f (o mid).2).2
  · exact mid
  · exact (o mid).2

theorem coordinates : Chart child q := by
  apply chart_by_columns (piece 1 - piece 2) (piece 2)
  · rw [map_sub, weights_single, weights_single]; decide
  · rw [weights_single]; decide
  · apply fork_respects
    decide
  intro i
  let f := fun j => project child (piece j)
  have h : f 0 = f 0 + f 3 := fork_relation rules 0
  have g : f 3 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  have o : f 3 = f 0 + f 4 := fork_relation rules 3
  have v : f 4 = f 1 + f 2 := fork_relation rules 4
  have a : f 0 = -(f 1 + f 2) := eq_neg_of_add_eq_zero_left (by rw [← v, ← o, g])
  rw [weights_single, map_sub]
  change f i = (labels i).1 • (f 1 - f 2) + (labels i).2 • f 2
  fin_cases i <;> simp [labels, a, v, g] <;> abel

theorem frame : Frame child q 3 := by
  have w := twins (r := rules) (i := 1) (j := 2) (k := 3) labels rfl rfl
  have z := twins (r := rules) (i := 1) (j := 0) (k := 3) labels rfl rfl
  have u : mark child q right := w
  refine certify coordinates (by decide) u ?_ (potential (g := price) (by decide))
  have v := combine_mark z (scale_mark u (-2))
  exact v

def cornerBag : Col (Fin 5) := piece 0 + piece 2 + piece 2

theorem marked_class : Bag cornerBag ∧ q cornerBag = west ∧ trays child cornerBag := by
  have b : Bag cornerBag := bag_more (bag_more (piece_bag 0) (piece_bag 2).1) (piece_bag 2).1
  have w : q cornerBag = west := by
    rw [cornerBag, map_add, map_add, weights_single, weights_single]
    decide
  exact ⟨b, w, (tray_test reach coordinates _ b).mpr
    ((frame.stationary _).mpr (by rw [w]; exact dvd_zero _))⟩

theorem five_laws (z : Col (Fin 5)) (bz : Bag z) :
    (∃! μ, Law child q μ ∧ μ (q cornerBag) (q cornerBag) = q z) ↔ trays child z :=
  answer_on_bags reach coordinates marked_class.1 bz marked_class.2.1 marked_class.2.2

end SplitArithmetic.Five
