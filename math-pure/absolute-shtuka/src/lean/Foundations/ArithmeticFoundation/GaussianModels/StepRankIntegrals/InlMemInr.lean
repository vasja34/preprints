-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.UpTopStart
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InfiniteExistsNotMemFinset

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace GaussianSeedModel
variable {m : GaussianSeedModel MixedAlphabetIndex} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ)
  {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)
include hJImpl h r
theorem IsAdmissibleSubringCondition.inl_mem_inr : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F := hJImpl.infinite_exists_not_mem_finset h r
end GaussianSeedModel

end ArithmeticProofFramework
