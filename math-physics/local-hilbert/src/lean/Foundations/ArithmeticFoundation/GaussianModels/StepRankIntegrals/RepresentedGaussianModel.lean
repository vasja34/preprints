-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionStepFunctions.FoundationsLemmas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

structure RepresentedGaussianModel where
  J : ColumnFunctional MixedAlphabetIndex
  Δ : ℕ → ColumnFunctional MixedAlphabetIndex
  M : FiniteMassSubmoduleSystem.{0} ℚ
  F : PartitionPath MixedAlphabetIndex → M.F
  model : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ
  rep : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F
  gen : ∀ (ι : Type) [Fintype ι], M.genClosure (subStepRankIntegrals PartitionPath.IsFinitelySupportedFiltration F) ι = Set.univ
  prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F
  add : ∀ I I' (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x
  dist_lift : ∀ (ϱ : ℝ≥0) I (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def GaussianSeedModel.IsAdmissibleSubringCondition (m : GaussianSeedModel MixedAlphabetIndex) (J : ColumnFunctional MixedAlphabetIndex) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (I : Finset MixedAlphabetIndex),
    s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration → s.IsSupportedOn I →
      Tendsto (fun ϱ : ℝ => integratedColumnRank m.F (s.mapLabels (PartitionPath.lift ϱ I))) atTop (𝓝 (J s))

end ArithmeticProofFramework
