-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.InstFintypePriority
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace hPowIdentitySumsOverCutAndInteriorCoordinates
open Finset MulUnusedSectionVarsTheory


open Classical
noncomputable section
variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P : Type} [Fintype V]
  {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → W) → E}

lemma prod_identity_indep {p : Prop} (h : (adjoinEqTop p : E) ≠ 0) : p := by by_contra hp; simp [hp] at h

def SubmoduleCompletion {k : ℕ} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) : Prop :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
end hPowIdentitySumsOverCutAndInteriorCoordinates
