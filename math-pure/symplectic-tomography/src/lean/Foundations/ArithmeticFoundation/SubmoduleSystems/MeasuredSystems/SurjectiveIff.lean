-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.ElimInr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R]
theorem surjective_iff (M : SubmoduleSystem.{u} R) (c : M.RealZMODCondition) : ∃ (N : SubmoduleSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B := ElimCompMapPullTheory.surjective_iff M c
end SubmoduleSystem

end ArithmeticProofFramework
