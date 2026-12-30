import Observations.DecisionCost
import Observations.Boundary

/-! Printed controls for the one question on three sheets, a changed
number of markers and the short parity sample. -/
namespace Observations.Examples
def two (M : Menu Bool) (x : Obj Bool) := Yes M 2 (compile (balanced 2)) x

theorem two_iff (M : Menu Bool) (w : List Bool) : two M (pair w) ↔ Home M w :=
  (reads_balanced M (by decide : 2 ≤ 2) _).trans
    (at_home (x:=pair w) (by decide : 0 < 2) (by decide : 2 ≤ 2))

theorem higher (M : Menu Bool) (w : List Bool) : ¬two M (four w) := by
  intro h
  obtain ⟨z,e,f⟩ := (reads_balanced M (by decide : 2 ≤ 2) _).mp h
  have t : z.level = 4 := e.1
  unfold size at f
  omega

theorem all_rows :
    (∀ M, two M (pair [])) ∧
    (¬two first (pair [A]) ∧ ¬two second (pair [A]) ∧ two third (pair [A])) ∧
    (¬two first (pair [A,A]) ∧ two second (pair [A,A]) ∧ two third (pair [A,A])) ∧
    (∀ M, ¬two M (four [])) := by
  simp only [two_iff,Home,balance_iff,parity_iff]
  exact ⟨fun _ => same_word _,⟨by decide,by decide,trivial_return _⟩,
    ⟨by decide,rfl,trivial_return _⟩,fun M => higher M _⟩

def firstTwo : Query Bool := either (compile (balanced 2)) (.move 0 [B,B] (compile (balanced 2)))

theorem sample_exact (u : List Bool) :
    Yes first 2 firstTwo (pair u) ↔ balance u = 0 ∨ balance u = 2 := by
  rw [firstTwo,either_read]
  change two first (pair u) ∨ two first (pair (u++[B,B])) ↔ _
  rw [two_iff,two_iff]
  simp only [Home,balance_iff,balance_add,show balance [] = 0 from rfl,
    show balance [B,B] = -2 from rfl]
  omega

theorem sample_cost : Allowed AnySide 4 2 firstTwo := by
  have h : Allowed (AnySide (α:=Bool)) 4 2 (compile (balanced 2)) :=
    compile_allowed (balanced_plan (by decide : 2 ≤ 2) (by decide)) _
  exact either_admit h (.move _ _ (fun _ _ => trivial) h)

theorem sample_limit :
    Yes first 2 firstTwo (pair []) ∧ ¬Yes first 2 firstTwo (pair [A]) ∧
    Yes first 2 firstTwo (pair [A,A]) ∧ ¬Yes first 2 firstTwo (pair [A,A,A]) ∧
    EvenSide [A,A,A,A] ∧ ¬Yes first 2 firstTwo (pair [A,A,A,A]) := by
  simp only [sample_exact,EvenSide]
  decide

theorem sharp_cut_example :
    pairPlan 5 10 13 4 ≠ none ∧ pairPlan 5 11 14 4 = none ∧
    pairPlan 5 11 15 4 ≠ none ∧ pairPlan 5 12 15 5 = some [4,4,4] := by decide

end Observations.Examples
