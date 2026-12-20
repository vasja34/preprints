-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.Local

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BinaryIndex} {E : Finset ℝ}

abbrev moveCarrier (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j n : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    (MoveCarrier E → Fin n → MoveCarrierLocal ρ κ I j) → ℚ :=
  zMemRange (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (tendstoGtElimDistinct s I E j) n τ

def inlInlInr (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : MoveCarrier E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - ioiLogUniv (s.x i) I j
  | _, _ => 0

abbrev inlInrCard (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev inlInrPadicTensorValuations (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end ArithmeticProofFramework.FlatRealization
