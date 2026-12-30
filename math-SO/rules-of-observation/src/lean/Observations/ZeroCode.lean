import Observations.Literal

/-! Different literal instructions may realize the same zero map. -/
namespace Observations.Signed
open Term

def spelling : Term → List Nat
  | .a => [0]
  | .b => [1]
  | .c => [2]
  | .join x y => spelling x ++ spelling y

def triple := a ◇ b ◇ c
def zeroCode := replace triple triple triple

theorem triple_zero (x : Term) : zeroCode x ≃ₛ c := by
  have h : triple ≃ₛ c := (Eqv.pair Eqv.splitC.symm (Eqv.refl _)).trans cc
  induction x with
  | a | b | c => exact h
  | join u v i j => exact (Eqv.pair i j).trans cc

theorem literal_success (x : Term) :
    (spelling (expandAll (zeroCode x))).Perm (spelling (zeroCode (expandAll x))) := by
  induction x with
  | a | b | c => decide
  | join u v i j => exact i.append j

end Observations.Signed
