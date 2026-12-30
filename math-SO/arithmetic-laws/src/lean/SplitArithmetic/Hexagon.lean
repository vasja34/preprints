import SplitArithmetic.SquareOrder

/-! The same number of letters and the same additive group. The
permutation-selected operation now has trace one. -/
namespace SplitArithmetic.Hexagon

def rule : Fin 6 → Fin 6 × Fin 6 := ![(5,1),(0,2),(1,3),(2,4),(3,5),(4,0)]
def value : Fin 6 → Plane := ![right,up,(-1,1),west,(0,-1),(1,-1)]
def turn : Fin 6 → Fin 6 := ![1,2,3,4,5,0]
def S : Op := ⟨0,-1,1,1⟩

theorem sheet : Sheet (fork rule) := by
  apply closure
  intro C h j
  have a : C 0 → C 5 ∧ C 1 := h 0
  have b : C 1 → C 0 ∧ C 2 := h 1
  have c : C 2 → C 1 ∧ C 3 := h 2
  have d : C 3 → C 2 ∧ C 4 := h 3
  have e : C 4 → C 3 ∧ C 5 := h 4
  have f : C 5 → C 4 ∧ C 0 := h 5
  have t : C 0 := by
    obtain ⟨i,v⟩ := j
    fin_cases i
    · exact v
    · exact (b v).1
    · exact (b (c v).1).1
    · exact (b (c (d v).1).1).1
    · exact (f (e v).2).2
    exact (f v).2
  have z := (b (a t).2).2
  intro k
  fin_cases k <;> first | exact t | exact (a t).2 | exact z | exact (c z).2 | exact (f (a t).1).1 | exact (a t).1

theorem chart : Chart (fork rule) (weights value) := by
  apply chart_by_columns (piece 0) (piece 1)
  · rw [weights_single];rfl
  · rw [weights_single];rfl
  · apply fork_respects
    decide
  intro i
  let f := fun j => project (fork rule) (piece j)
  have a : f 1 = f 0+f 2 := fork_relation rule 1
  have b : f 2 = f 1+f 3 := fork_relation rule 2
  have c : f 3 = f 2+f 4 := fork_relation rule 3
  have d : f 0 = f 5+f 1 := fork_relation rule 0
  have x : f 2 = f 1 - f 0 := by rw [a];abel
  have y : f 3 = -f 0 := by rw [← add_left_cancel_iff (a:=f 1),← b,x];abel
  have u : f 4 = -f 1 := by rw [← add_left_cancel_iff (a:=f 2),← c,y,x];abel
  have z : f 5 = f 0-f 1 := by rw [d];abel
  rw [weights_single]
  change f i = (value i).1 • f 0 + (value i).2 • f 1
  fin_cases i <;> simp [value,right,up,west,x,y,u,z] <;> abel

theorem rotation : turns rule value S := by
  refine ⟨⟨turn,?_,?_,?_⟩,?_⟩
  · apply Finite.injective_iff_bijective.mp
    unfold Function.Injective;decide
  · unfold follows;decide
  · decide
  decide

end SplitArithmetic.Hexagon
