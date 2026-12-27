-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev GradedFamily (M : FiniteMassSubmoduleSystem.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def GradedFamily.FamIsSaturatedCondition (a : GradedFamily M) : Prop := ∀ α β e, (a e).map (linearMulMatrix α β e) ≤ a (e + 1)
def GradedFamily.IsSaturated (a : GradedFamily M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).comap (linearMulMatrix α β e) = a e
def GradedFamily.famGradedFamily (a : GradedFamily M) : GradedFamily M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).comap (polyMulMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def comapEqValuation (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def GradedFamily.pull (q : ℕ) (a : GradedFamily M) : GradedFamily M := fun e => ⨅ r : Fin q, (a _).comap (comapEqValuation K q r e)
end BinaryForms
end ArithmeticProofFramework
