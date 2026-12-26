-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InlMemInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

theorem GaussianSeedModel.nonempty_represented_gaussian_model_of_seed (m : GaussianSeedModel MixedAlphabetIndex) : Nonempty RepresentedGaussianModel :=
  let ⟨J, Δ, hJImpl, h⟩ := m.exists_at_top_tendsto
  let ⟨M, F, r, gen⟩ := h.exists_integral_model aeval_iff_imp_map
  ⟨⟨J, Δ, M, F, h, r, gen, hJImpl.inl_mem_inr h r, hJImpl.add h r, hJImpl.lift h r, hJImpl.distance_of_lift h r⟩⟩

end ArithmeticProofFramework
