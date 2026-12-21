-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.DualNumber
public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.DyadicCycleSpan

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound

theorem dyadic_cycle_lower_bound : DyadicCycleLowerBound :=
  Classical.byContradiction fun h => dual_number_dyadic_cycle_approximation (ForAllDataTranscendentalCondition.perm_condition h) (ForAllDataTranscendentalCondition.hspan_cond_dyadic_cycle_span h)

end ArithmeticProofFramework.DyadicCycleBound
