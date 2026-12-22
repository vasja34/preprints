-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.AddCommMonoidEquivFinOfCardEq

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset


variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ} {u v w : V}

lemma pow_identity_tensor_valuation_metrics (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by simp

end MulUnusedSectionVarsTheory
