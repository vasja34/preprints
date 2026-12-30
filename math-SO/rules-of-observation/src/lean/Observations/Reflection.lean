import Observations.Windows

/-! With no side additions the AB question language is invariant under
interchange of the two letters, irrespective of both budgets. -/
namespace Observations.Examples
variable {x y : Obj Bool} {m t k : Nat} {q : Query Bool}

def reflectedObj (x : Obj Bool) : Obj Bool :=
  ⟨x.level,x.side.map Bool.not,by simpa using x.nonempty⟩

theorem reflected_twice (x : Obj Bool) : reflectedObj (reflectedObj x) = x := by
  cases x
  simp [reflectedObj,List.map_map,Function.comp_def]

theorem reverse_excess (s : List Bool) : balance (s.map Bool.not) = -balance s := by
  induction s with
  | nil => decide
  | cons a s ih =>
    cases a <;> simp [balance,A,B] at * <;> omega

theorem reflected_same (h : Same first m x y) :
    Same first m (reflectedObj x) (reflectedObj y) := by
  refine ⟨h.1,?_⟩
  by_cases e : m ≤ x.level
  · have b := preserved (same_state h)
    simp [reflectedObj,e,balance_iff,reverse_excess,b]
  simp only [reflectedObj,e,↓reduceIte]
  exact ((low_iff (by omega : x.level < m)).mp h).2.map _

theorem reflected_plus (x y : Obj Bool) :
    reflectedObj (plus x y) = plus (reflectedObj x) (reflectedObj y) := by
  simp [reflectedObj,plus,List.map_append]

theorem reflected_read (a : Allowed NoSide k t q) :
    Yes first m q x ↔ Yes first m q (reflectedObj x) := by
  induction a generalizing x with
  | top => exact Iff.rfl
  | both _ _ i j => exact and_congr i j
  | neg _ i => exact not_congr i
  | raise _ _ _ i => exact i
  | move d w e _ i =>
    cases w with
    | cons a s => exact False.elim (e a (by simp))
    | nil =>
      have l : reflectedObj (shift x d []) = shift (reflectedObj x) d [] := by simp [shift,reflectedObj]
      rw [Yes,Yes,← l]; exact i
  | parts _ _ i j =>
    constructor
    · rintro ⟨s,u,h,b,c⟩
      have f := reflected_same h
      rw [reflected_plus] at f
      exact ⟨_,_,f,i.mp b,j.mp c⟩
    rintro ⟨s,u,h,b,c⟩
    have f := reflected_same h
    rw [reflected_plus,reflected_twice] at f
    exact ⟨_,_,f,i.mp b,j.mp c⟩

theorem opposite_tie (a : Allowed NoSide k t q) (g : m ≤ x.level)
    (l : x.level=y.level) (h : balance y.side = -balance x.side) :
    Yes first m q x ↔ Yes first m q y := by
  apply (reflected_read a).trans
  apply respects
  rw [high_iff (show m ≤ (reflectedObj x).level from g)]
  exact ⟨l,balance_iff.mpr ((reverse_excess _).trans h.symm)⟩

end Observations.Examples
