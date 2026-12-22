-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset

def MeasureSubgroupEquivCondition {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype Y]
    (S : (V → X) → K) (T : (V → Y) → K) : Prop :=
  ∃ A : V → X → Y → K, ∀ x, S x = ∑ y : V → Y, (∏ v, A v (x v) (y v)) * T y

variable (K : Type) [Field K]

variable {K}
def AddCommMonoidCondition {α : Type} [AddCommMonoid α] (P : α → Prop) (r : ℕ) (F : α) : Prop :=
  ∃ t : Fin r → α, (∀ i, P (t i)) ∧ F = ∑ i, t i

abbrev BinaryVector (n : ℕ) := Fin n → ZMod 2

def matrixTensorValuationMetrics (K : Type) [Field K] (n : ℕ) : Matrix (BinaryVector n) (BinaryVector n) K :=
  fun x y => (-1) ^ (∑ i, x i * y i).val

end MulUnusedSectionVarsTheory
