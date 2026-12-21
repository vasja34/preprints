-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.SubmoduleSystemSub
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.SubEqApp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem local_resolution_data_ne_zero_sub_eq_app : Nonempty τ.Real :=
  let ⟨P⟩ := τ.submodule_system_sub_tagged_functional_realization
  let ⟨_, ⟨e⟩⟩ := P.N.exists_closeds_mv_polynomial P.pow_dvd_ideal
  P.local_resolution_data_ne_zero_sub_eq_app e

end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
