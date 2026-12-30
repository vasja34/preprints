import Observations.Displays
import Observations.Questions

/-! Two different choices of observation on the same signed sheet.
The depth here is the length of an addition, not product nesting. -/
namespace Observations.Signed
open Term

def addLetters (x : Term) : List Letter → Term
  | [] => x
  | l :: w => addLetters (x ◇ readTerm (.piece l)) w

def answers (d : Nat) (x y : Term) :=
  ∀ w : List Letter, w.length ≤ d → (addLetters x w ≃ₛ c ↔ addLetters y w ≃ₛ c)

def march : Nat → Term
  | 0 => a
  | n+1 => march n ◇ a

theorem march_value (n : Nat) : weight (march n) = (n:Int)+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [march,weight,weight,ih,Int.natCast_succ]

theorem bounded_drop (x : Term) (w : List Letter) :
    weight x - w.length ≤ weight (addLetters x w) := by
  induction w generalizing x with
  | nil => simp [addLetters]
  | cons l w ih =>
    have z := ih (x ◇ readTerm (.piece l))
    rw [addLetters,List.length_cons]
    rw [weight] at z
    cases l <;> simp only [readTerm,weight] at z ⊢ <;> omega

theorem backward (x : Term) (n : Nat) :
    weight (addLetters x (List.replicate n .second)) = weight x - n := by
  induction n generalizing x with
  | zero => simp [addLetters]
  | succ n ih =>
    rw [List.replicate_succ,addLetters,ih,weight,readTerm,weight]
    omega

theorem hierarchy (d : Nat) : answers d (march d) (march (d+1)) ∧
    ¬answers (d+1) (march d) (march (d+1)) := by
  constructor
  · intro w l
    have p := bounded_drop (march d) w
    have q := bounded_drop (march (d+1)) w
    rw [march_value] at p q
    rw [weight_iff,weight_iff,weight]; omega
  intro e
  have h := e (List.replicate (d+1) .second) (by simp)
  rw [weight_iff,weight_iff,weight,backward,backward,march_value,march_value] at h
  omega

def silent : Query Letter → Term → Prop
  | .top, _ => True
  | .neg q, x => ¬silent q x
  | .both q r, x => silent q x ∧ silent r x
  | .move d w q, x => silent q (addLetters x (List.replicate d .idle ++ w))
  | .parts q r, x => ∃ u v, u ◇ v ≃ₛ x ∧ silent q u ∧ silent r v

theorem silence (q : Query Letter) (x y : Term) : silent q x ↔ silent q y := by
  induction q generalizing x y with
  | top => exact Iff.rfl
  | neg _ i => exact not_congr (i x y)
  | both _ _ i j => exact and_congr (i x y) (j x y)
  | move _ _ _ i => exact i _ _
  | parts _ _ i j =>
    constructor
    · rintro ⟨u,v,_,a,b⟩
      exact ⟨y,c,neutral _,(i _ _).mp a,(j _ _).mp b⟩
    rintro ⟨u,v,_,a,b⟩
    exact ⟨x,c,neutral _,(i _ _).mp a,(j _ _).mp b⟩

end Observations.Signed
