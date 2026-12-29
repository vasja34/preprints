import Splitting.Samples
import Splitting.Repetition

namespace Splitting
open Term Form

/-- A bridge for the finite search, including a repeated setting. -/
theorem screen_chart (u v w : Term) :
    screen u v w = true ↔ ∃ j : Int, weight w - weight u = 2 * (weight v - weight u) * j := by
  rw [screen,reachable_iff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨weight p,?_⟩
    have e := (weight_iff _ _).mp h
    simp only [translate_action,weight,reflected] at e
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.two_mul]
    exact e.symm
  · rintro ⟨j,h⟩
    refine ⟨showForm (readInt j), (weight_iff _ _).mpr ?_⟩
    simp only [translate_action,weight,reflected,weight_onto]
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.two_mul] at h
    exact h.symm

theorem screen_four (x : Term) : screen c two x = four x := by
  apply Bool.eq_iff_iff.mpr
  rw [screen_chart,four,decide_eq_true_eq]
  simp only [two,weight,Int.sub_zero]
  change (∃ j : Int, weight x = 4 * j) ↔ _
  constructor
  · rintro ⟨j,h⟩
    omega
  · intro h
    exact ⟨weight x / 4,by omega⟩

theorem unknown_light :
    Respects lamp ∧ Respects four ∧ row four b c (a ◇ a) = false ∧
    row four b c c = true ∧ row four b a a = true ∧
    lamp (b ◇ b ◇ b ◇ b) ≠ four (b ◇ b ◇ b ◇ b) :=
  ⟨lamp_object,four_object,rfl,rfl,rfl,by decide⟩

open Repetition

def normalizedJoin (x y : Form) := normal (showForm x ◇ showForm y)

theorem join_value (x y : Form) :
    value (normalizedJoin x y) = value x + value y := by
  rw [normalizedJoin,agreement,weight,← agreement,← agreement,normal_show,normal_show]

theorem evaluate_value (x : Form) (w : Word) :
    value (evaluate normalizedJoin w x) = (size w : Int) * value x := by
  induction w with
  | var => simp [evaluate,size]
  | pair p q hp hq => simp only [evaluate,join_value,hp,hq,size,Int.natCast_add,Int.add_mul]

theorem repeat_at_a (n : Nat) :
    evaluate normalizedJoin (chain n) (normal a) = pos (grow n) := by
  have h := evaluate_value (normal a) (chain n)
  rw [size_chain,agreement,weight,Int.mul_one] at h
  have e := congrArg readInt h
  rw [read_value] at e
  exact e

theorem sheet_counting : LengthLaw normalizedJoin := by
  apply (criterion _).mpr
  constructor
  · intro s t h x
    have e : value (evaluate normalizedJoin s x) = value (evaluate normalizedJoin t x) := by
      rw [evaluate_value,evaluate_value,h]
    simpa only [read_value] using congrArg readInt e
  · intro n m ne
    refine ⟨normal a,?_⟩
    rw [repeat_at_a,repeat_at_a]
    intro bad
    have h := congrArg strokes (Form.pos.inj bad)
    rw [length_grow,length_grow] at h
    exact ne h

end Splitting
