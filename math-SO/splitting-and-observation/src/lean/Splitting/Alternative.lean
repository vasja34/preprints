import Splitting.Repetition

/-! A change of one production in a four-type presentation. -/
namespace Splitting.Alternative
open Repetition Repetition.Count

inductive Expr where
  | letter (u : Count)
  | join (p q : Expr)

open Expr
local infixl:65 " ⬝ " => Expr.join

/-- Disable the last constructor to use just the original sheet. -/
inductive Move (extra : Bool) : Expr → Expr → Prop where
  | refl (u) : Move extra u u
  | symm {u v} : Move extra u v → Move extra v u
  | trans {u v w} : Move extra u v → Move extra v w → Move extra u w
  | add {u v s t} : Move extra u v → Move extra s t → Move extra (u ⬝ s) (v ⬝ t)
  | commute (u v) : Move extra (u ⬝ v) (v ⬝ u)
  | associate (u v w) : Move extra ((u ⬝ v) ⬝ w) (u ⬝ (v ⬝ w))
  | neutral : Move extra (letter e) (letter e ⬝ letter e)
  | single : Move extra (letter x) (letter x ⬝ letter e)
  | double : Move extra (letter even) (letter x ⬝ letter x)
  | triple : Move extra (letter odd) (letter x ⬝ letter even)
  | option : extra = true → Move extra (letter even) (letter x ⬝ letter odd)

def length : Expr → Nat
  | .letter e => 0
  | .letter x => 1
  | .letter even => 2
  | .letter odd => 3
  | u ⬝ v => length u + length v

theorem before {s t} (h : Move false s t) : length s = length t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | add _ _ ih jh => simp only [length,ih,jh]
  | commute => exact Nat.add_comm _ _
  | associate => exact Nat.add_assoc _ _ _
  | option h => contradiction
  | _ => rfl

theorem unit {extra : Bool} (t : Expr) : Move extra (t ⬝ letter e) t := by
  have ax : Move extra (letter x ⬝ letter e) (letter x) := Move.single.symm
  have yy : Move extra (letter even ⬝ letter e) (letter even) :=
    (Move.add Move.double (.refl _)).trans ((Move.associate _ _ _).trans
      ((Move.add (.refl _) ax).trans Move.double.symm))
  induction t with
  | letter u =>
    cases u with
    | e => exact Move.neutral.symm
    | x => exact ax
    | even => exact yy
    | odd => exact (Move.add Move.triple (.refl _)).trans ((Move.associate _ _ _).trans
        ((Move.add (.refl _) yy).trans Move.triple.symm))
  | join _ _ _ ih => exact (Move.associate _ _ _).trans (Move.add (.refl _) ih)

def copies : Nat → Expr
  | 0 => letter x
  | n+1 => copies n ⬝ letter x

theorem lengths (n : Nat) : length (copies n) = n+1 := by
  induction n <;> simp_all [length,copies]

theorem distinct {n m : Nat} (h : n ≠ m) : ¬ Move false (copies n) (copies m) := by
  intro k
  have a := before k
  rw [lengths,lengths] at a
  omega

def mark : Expr → Count
  | .letter u => u
  | u ⬝ v => plus (mark u) (mark v)

theorem preserved {s t} (h : Move true s t) : mark s = mark t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | add _ _ ih jh => simp only [mark,ih,jh]
  | commute => exact countermodel.1 _ _
  | associate => exact countermodel.2.1 _ _ _
  | _ => rfl

theorem transient (n : Nat) :
    Move true (copies (n+1)) (letter (cycle (n+1))) := by
  induction n with
  | zero => exact Move.double.symm
  | succ n ih =>
    rw [copies]
    refine (Move.add ih (.refl _)).trans ((Move.commute _ _).trans ?_)
    unfold cycle
    split <;> split <;> first | exact Move.triple.symm | exact (Move.option rfl).symm | omega

theorem separate (i j : Count) : Move true (letter i) (letter j) ↔ i = j :=
  ⟨fun h => preserved h, fun h => h ▸ Move.refl _⟩

theorem actual_collapse {V : Type} (f : V → V → V) (g : Expr → V)
    (respect : ∀ s t, Move true s t → g s = g t)
    (add : ∀ s t, g (s ⬝ t) = f (g s) (g t))
    (cancel : ∀ u v w, f u w = f v w → u = v) :
    g (letter x) = g (letter odd) := by
  apply cancel _ _ (g (letter x))
  rw [← add, ← add]
  exact respect _ _ (Move.double.symm.trans ((Move.option rfl).trans (.commute _ _)))

end Splitting.Alternative
