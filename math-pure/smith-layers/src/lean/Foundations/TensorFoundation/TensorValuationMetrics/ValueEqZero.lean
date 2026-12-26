-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.PowIdentity
public import TensorFoundation.TensorValuationMetrics.Matrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset


variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ} {u v w : V}

lemma value_eq_zero_convex_hull_perimeters {p : Prop} (h : ¬ p) : (adjoinEqTop p : K) = 0 := by simp [h]

variable [DecidableEq ι]

end MulUnusedSectionVarsTheory
