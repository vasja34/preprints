-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TensorFoundation.TensorValuationMetrics.FinFunctionFinEquivComp
public import TensorFoundation.TensorValuationMetrics.Unfold
public import TensorFoundation.TensorValuationMetrics.CommProdSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TensorFoundation.TensorValuationMetrics.ValuationLeOne

@[expose] public section

namespace IntegralBoundCenCondition
class Val where
  K : Type
  [i1_impl : Field K]
  [i2_impl : Fintype K]
attribute [instance] Val.i1_impl Val.i2_impl
open Finset MulUnusedSectionVarsTheory Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm sum_identity pow_strict_bound)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end IntegralBoundCenCondition
