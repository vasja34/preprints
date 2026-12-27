-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IsClosedConvexNonempty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

class RadialMetricAction (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  dist_smul_eq_mul : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  dist_smul_smul_eq_abs_sub : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]
def radius (x : X) : ℝ := dist x 0
def conePairing (x y : X) : ℝ := (radius x ^ 2 + radius y ^ 2 - dist x y ^ 2) / 2
variable [IsCompleteCAT0 X]
def box (x y : X) : X := (2 : ℝ≥0) • IsCompleteCAT0.mid x y
scoped infixl:65 " ⊞₂ " => box
structure SmulBoxMatrixInfixlData (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y
def IdealIndRenameBindData (n n' z : X) : Prop := conePairing z n + conePairing z n' = 0
def succBoxMem (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => succBoxMem x n ⊞₂ x n
end RadialMetricAction

end ArithmeticProofFramework
