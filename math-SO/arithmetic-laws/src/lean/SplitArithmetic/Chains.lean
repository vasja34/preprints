import SplitArithmetic.Labels

/-! A chain indexed by j has a head, distinct h-name rows, and a
designated end. Generator and returning names remember themselves. -/
namespace SplitArithmetic.Build
open Finset
variable {Q R A : Type} {h : ℕ}

structure Plan (Q R : Type) (h : ℕ) where
  extra : Option Q → Finset Q
  word : Option Q → Rows Q h
  target : Option Q → R
  covers : ∀ j, Covers (word j)
  width : ∀ j, (extra j).card+1 = h
  avoids : ∀ i, i ∉ extra (some i)
  onto : Function.Surjective target

namespace Plan
variable (P : Plan Q R h)

abbrev Names := Q ⊕ R ⊕ (Σ j, Fin (P.word j).length)

def letter (i : Q) : P.Names := .inl i
def back (x : R) : P.Names := .inr (.inl x)
def node (j : Option Q) (k : Fin (P.word j).length) : P.Names := .inr (.inr ⟨j,k⟩)

def path (j : Option Q) (k : ℕ) : P.Names :=
  if v : k < (P.word j).length then P.node j ⟨k,v⟩ else P.back (P.target j)

theorem path_stop (j : Option Q) :
    P.path j (P.word j).length = P.back (P.target j) := dite_eq_right (lt_irrefl _)

theorem inject : Function.Injective P.letter := fun _ _ e => Sum.inl.inj e

theorem path_away (i : Q) (j : Option Q) (k : ℕ) : P.path j k ≠ P.letter i := by
  unfold path
  split <;> simp [letter,node,back]

variable [DecidableEq Q] [DecidableEq R]

def branch (j : Option Q) (k : ℕ) (S : Finset Q) :=
  insert (P.path j k) (S.image P.letter)

def children : P.Names → Finset P.Names
  | .inl i => insert (P.letter i) (P.branch (some i) 0 (P.extra (some i)))
  | .inr (.inl x) => insert (P.back x) (P.branch none 0 (P.extra none))
  | .inr (.inr ⟨j,k⟩) => P.branch j (k.val+1) ((P.word j).get k).val

def matrix : ArrayZ P.Names := Matrix.of fun i j => block (P.children j) i

theorem column (i : P.Names) : P.matrix.col i = block (P.children i) := rfl

theorem column_at (i j : P.Names) :
    P.matrix i j = if i ∈ P.children j then 1 else 0 := by
  change (∑ k ∈ P.children j,piece k) i = _
  simp [piece_at]

theorem branch_sep (j : Option Q) (k : ℕ) (S : Finset Q) :
    P.path j k ∉ S.image P.letter := by
  rintro u
  obtain ⟨i,_,e⟩ := mem_image.mp u
  exact P.path_away _ _ _ e.symm

theorem letter_sep (i : Q) :
    P.letter i ∉ P.branch (some i) 0 (P.extra (some i)) := by
  intro g
  rcases mem_insert.mp g with e|a
  · exact P.path_away _ _ _ e.symm
  obtain ⟨x,t,e⟩ := mem_image.mp a
  exact P.avoids i (P.inject e ▸ t)

variable [Nonempty Q]

theorem back_sep (x : R) : P.back x ∉ P.branch none 0 (P.extra none) := by
  intro g
  rcases mem_insert.mp g with e|a
  · unfold path at e
    rw [dite_eq_left (List.length_pos_iff.mpr (covers_nonempty (P.covers none)))] at e
    simp [back,node] at e
  obtain ⟨i,_,y⟩ := mem_image.mp a
  simp [letter,back] at y

theorem count (i : P.Names) : (P.children i).card = h+1 := by
  have g (j : Option Q) (k : ℕ) (S : Finset Q) :
      (P.branch j k S).card = S.card + 1 := by
    rw [branch,card_insert_of_notMem (P.branch_sep _ _ _),card_image_of_injective _ P.inject]
  rcases i with i | (x | ⟨j,k⟩)
  · rw [children,card_insert_of_notMem (P.letter_sep _),g,P.width]
  · rw [children,card_insert_of_notMem (P.back_sep _),g,P.width]
  rw [children,g,((P.word j).get k).property]

end Plan
end SplitArithmetic.Build
