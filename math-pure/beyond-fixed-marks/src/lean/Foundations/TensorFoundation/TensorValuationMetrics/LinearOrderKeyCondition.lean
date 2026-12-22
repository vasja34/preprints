-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.SubmoduleCompletion

@[expose] public section

namespace hPowIdentitySumsOverCutAndInteriorCoordinates
open Finset MulUnusedSectionVarsTheory
open Classical
noncomputable section

def minMaxLinearOrderKeyCondition {α : Type} [LinearOrder α] {u : ℕ} (l : BinaryVector u × Fin u) (it : BinaryVector u → α) (p : BinaryVector u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def ValuationSubringEquivPermToLexData {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (BinaryVector u × Fin u) → (BinaryVector u → α) → Prop
  | [], _ => True
  | l :: leCiSupBddAboveRangeLe, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      ValuationSubringEquivPermToLexData key leCiSupBddAboveRangeLe (minMaxLinearOrderKeyCondition l it)
def LinearOrderKeyCondition : Prop := ∀ u, ∃ ly : List (BinaryVector u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : BinaryVector u → α, ValuationSubringEquivPermToLexData key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end hPowIdentitySumsOverCutAndInteriorCoordinates
