import SplitArithmetic.Shuffles
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The square presentation. The cyclic direction is available by
relabeling, although neither axis belongs to the stationarity mark. -/
namespace SplitArithmetic.Compass

def rule : Fin 6 → Fin 6 × Fin 6 := ![(0,4),(1,5),(2,4),(3,5),(1,3),(0,2)]
def value : Fin 6 → Plane := ![right,up,west,(0,-1),0,0]
def turn : Fin 6 → Fin 6 := ![1,2,3,0,5,4]
def J : Op := ⟨0,-1,1,0⟩

theorem sheet : Sheet (fork rule) := by
  apply closure
  intro S h j
  have a : S 0 → S 0 ∧ S 4 := h 0
  have b : S 1 → S 1 ∧ S 5 := h 1
  have c : S 2 → S 2 ∧ S 4 := h 2
  have d : S 3 → S 3 ∧ S 5 := h 3
  have x : S 4 → S 1 ∧ S 3 := h 4
  have y : S 5 → S 0 ∧ S 2 := h 5
  have e : S 5 → S 4 := fun z => (a (y z).1).2
  have t : S 4 := by
    obtain ⟨i,v⟩ := j
    fin_cases i
    · exact (a v).2
    · exact e (b v).2
    · exact (c v).2
    · exact e (d v).2
    · exact v
    exact e v
  have u := (b (x t).1).2
  intro k
  fin_cases k <;> first | exact (x t).1 | exact (x t).2 | exact (y u).1 | exact (y u).2 | exact t | exact u

theorem chart : Chart (fork rule) (weights value) := by
  apply chart_by_columns (piece 0) (piece 1)
  · rw [weights_single];rfl
  · rw [weights_single];rfl
  · apply fork_respects
    decide
  intro i
  let f := fun j => project (fork rule) (piece j)
  have a : f 0 = f 0+f 4 := fork_relation rule 0
  have b : f 1 = f 1+f 5 := fork_relation rule 1
  have x : f 4 = 0 := add_left_cancel (a.symm.trans (add_zero _).symm)
  have y : f 5 = 0 := add_left_cancel (b.symm.trans (add_zero _).symm)
  have u : f 4 = f 1 + f 3 := fork_relation rule 4
  have v : f 5 = f 0 + f 2 := fork_relation rule 5
  have c : f 2 = -f 0 := eq_neg_of_add_eq_zero_right (v.symm.trans y)
  have d : f 3 = -f 1 := eq_neg_of_add_eq_zero_right (u.symm.trans x)
  rw [weights_single]
  change f i = (value i).1 • f 0 + (value i).2 • f 1
  fin_cases i <;> simp [value,right,up,west,c,d,x,y]

theorem rotation : turns rule value J := by
  refine ⟨⟨turn,?_,?_,?_⟩,?_⟩
  · apply Finite.injective_iff_bijective.mp
    unfold Function.Injective;decide
  · unfold follows;decide
  · decide
  decide

end SplitArithmetic.Compass
