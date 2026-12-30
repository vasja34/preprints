import Observations.Instructions

/-! Literal commutation with one simultaneous expansion is stronger than
preservation of joins on classes, even after forgetting bracketing. -/
namespace Observations.Signed
open Term

def replace (u v w : Term) : Term → Term
  | .a => u
  | .b => v
  | .c => w
  | .join x y => replace u v w x ◇ replace u v w y

def expandAll := replace (a ◇ c) (b ◇ c) (a ◇ b)

def tally : Term → Nat
  | .a | .b => 0
  | .c => 1
  | .join x y => tally x + tally y

theorem additive_lift {f : Term → Term} (h : AddMap f) (x : Term) :
    replace (f a) (f b) (f c) x ≃ₛ f x := by
  induction x with
  | a | b | c => exact .refl _
  | join s t l r => exact (Eqv.pair l r).trans (h.2 s t).symm

theorem literal_failure :
    AddMap (replace c c c) ∧
    tally (expandAll (replace c c c c)) ≠ tally (replace c c c (expandAll c)) := by
  have h (x) : replace c c c x ≃ₛ c := by
    induction x with
    | a | b | c => exact .refl _
    | join _ _ l r => exact (Eqv.pair l r).trans cc
  exact ⟨⟨fun x y _ => (h x).trans (h y).symm, fun _ _ => .refl _⟩,by decide⟩

end Observations.Signed
