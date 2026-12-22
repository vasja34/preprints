-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import ArithmeticFoundation.GaussianModels.CentralLimitModels.AevalEqRange

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PowerInvariantGaussianModel
variable (Z : PowerInvariantGaussianModel)

theorem with_lp_identity {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration)
    (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) : Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) = Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  rcases le_total 0 ϑ with hValuePosLimConstAddLe | hValuePosLimConstAddLe
  · exact AntitoneIoiTheory.hx_model_eq Z hℓ R hx hx' hValuePosLimConstAddLe
  · rw [AntitoneIoiTheory.add_identity_det_gt_from_blocks (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hx hx', AntitoneIoiTheory.add_identity_det_gt_from_blocks Z.model.columnFunctionalAxioms hx hx',
      AntitoneIoiTheory.hx_model_eq Z hℓ R hx' hx (neg_nonneg.2 hValuePosLimConstAddLe)]
theorem hx_model {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) : ValuationBoundCondition PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.with_lp_identity hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem inr_bound_eq_step {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → PartitionPath MixedAlphabetIndex) (b : κ → ℝ) (hx : ∀ i, (x i).IsFinitelySupportedFiltration) :
    R.T.localRank (R.T.pureHull (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x i) (b i))) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [AntitoneIoiTheory.inrBoundSubmoduleSystem, AntitoneIoiTheory.stepFromColsIntervalIntegrableConst, zero_add, submodule_system_identity_gaussian_real_sub] using AntitoneIoiTheory.step_identity_aeval_eq_range Z hℓ R (Z.hx_model hℓ R) v hx b

end PowerInvariantGaussianModel

end ArithmeticProofFramework
