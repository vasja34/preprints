import Observations.Records

/-! Independence tests for the stated deletions only. Values used
in counterinterpretations are external to the assembly syntax. -/
namespace Observations.Deduction
open Term
variable {α β : Type} {S : α → Term α → Prop} {x y : Term α}

def foldTerm (g : β → β → β) (v : α → β) : Term α → β
  | .piece n => v n
  | .add u w => g (foldTerm g v u) (foldTerm g v w)

def Exchange (g : β → β → β) := ∀ x y, g x y = g y x
def Grouping (g : β → β → β) := ∀ x y z, g (g x y) z = g x (g y z)

theorem fold_sound {g : β → β → β} {v : α → β} (a : Exchange g) (b : Grouping g)
    (s : ∀ {i u}, S i u → v i = foldTerm g v u)
    (e : Derive S x y) : foldTerm g v x = foldTerm g v y := by
  induction e with
  | same => rfl
  | back _ ih => exact ih.symm
  | chain _ _ i j => exact i.trans j
  | wrap c _ ih =>
    induction c with
    | hole => exact ih
    | left _ _ h => exact congrArg (fun z => g z _) h
    | right _ _ h => exact congrArg (g _) h
  | base h =>
    cases h with
    | exchange => exact a _ _
    | group => exact b _ _ _
    | split l => exact s l

abbrev leftPiece : Term Bool := piece false
abbrev rightPiece : Term Bool := piece true
def marked (a : Bool) (i : Bool) (u : Term Bool) := i = a ∧ u = add leftPiece rightPiece
def emptySheet {α : Type} (_ : α) (_ : Term α) := False
def double (a : Unit) (x : Term Unit) := x = add (piece a) (piece a)

theorem merge_labels :
    Derive (marked false) leftPiece (add leftPiece rightPiece) ∧
    ¬Derive (marked true) leftPiece (add leftPiece rightPiece) := by
  refine ⟨.base (.split ⟨rfl,rfl⟩),fun e => ?_⟩
  have p : Exchange (· || ·) := by unfold Exchange; decide
  have q : Grouping (· || ·) := by unfold Grouping; decide
  have t := fold_sound (v:=id) p q (by rintro i u ⟨rfl,rfl⟩; rfl) e
  cases t

theorem hide_compounds :
    (∀ a b, Derive emptySheet (piece a) (piece b) ↔ Derive double (piece a) (piece b)) ∧
    ¬Derive emptySheet (piece ()) (add (piece ()) (piece ())) ∧
    Derive double (piece ()) (add (piece ()) (piece ())) := by
  refine ⟨by intro a b; cases a; cases b; exact iff_of_true (.same _) (.same _),?_,.base (.split rfl)⟩
  intro e
  have h := fold_sound (g:=fun a b : Nat => a+b) (v:=fun _ => 1)
    Nat.add_comm Nat.add_assoc (by intro _ _ a; cases a) e
  cases h

theorem hide_reading :
    Tie (fun _ => ()) leftPiece rightPiece ∧
    ¬Tie (foldTerm (· || ·) id) leftPiece rightPiece ∧
    ∀ {u v : Term Bool}, Derive emptySheet u v → Tie (foldTerm (· || ·) id) u v := by
  constructor
  · rfl
  constructor
  · intro h; cases h
  intro u v e
  exact fold_sound (by intro x y; cases x <;> cases y <;> rfl)
    (by intro x y z; cases x <;> cases y <;> cases z <;> rfl) (by intro _ _ a; cases a) e

def splits (g : β → β → β) (a b c : β) :=
  a = g a c ∧ b = g b c ∧ c = g a b

def tri (x y : Fin 3) : Fin 3 :=
  if x = y then x else if x = 0 then y else if y = 0 then x else 0

theorem without_exchange :
    Grouping (fun a _ : Bool => a) ∧ splits (fun a _ => a) false true false ∧
    ¬Exchange (fun a _ : Bool => a) := by
  exact ⟨fun _ _ _ => rfl,⟨rfl,rfl,rfl⟩,fun e => Bool.false_ne_true (e false true)⟩

theorem without_grouping :
    Exchange tri ∧ splits tri 1 2 0 ∧ ¬Grouping tri := by
  exact ⟨by unfold Exchange; decide,⟨rfl,rfl,rfl⟩,fun e => (by decide :
    tri (tri 1 1) 2 ≠ tri 1 (tri 1 2)) (e 1 1 2)⟩

theorem withhold_each :
    Exchange (· || ·) ∧ Grouping (· || ·) ∧
    (false ≠ (false || true) ∧ true = (true || true) ∧ true = (false || true)) ∧
    (true = (true || true) ∧ false ≠ (false || true) ∧ true = (true || false)) ∧
    (true = (true || false) ∧ true = (true || false) ∧ false ≠ (true || true)) := by
  unfold Exchange Grouping
  decide

end Observations.Deduction
