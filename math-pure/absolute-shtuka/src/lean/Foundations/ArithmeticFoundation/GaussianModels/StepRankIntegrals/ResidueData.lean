-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

structure ResidueData (A : GaussianGeometry ℚ) {T : ClosedSubmoduleSystem} (b : SpecializationData A.M T) (K : Type) [Field K] where
  res : GaussianGeometry K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  rank_reduction : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), FiniteMassSubmoduleSystem.rank (M := res.M) (red S) = FiniteMassSubmoduleSystem.rank S
  reduce_step : ∀ (x : PartitionPath MixedAlphabetIndex) a, x.IsFinitelySupportedFiltration → red ((A.F x).step a) = (res.F x).step a
  reduce_action : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  reduce_direct_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.directSum S' : A.M.Sub (ι ⊕ κ)) = (red S).directSum (red S')
  polynomial_identity_bound : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (intMatrixCast _ t) ≤ red (S.map (intMatrixCast ℚ t)) ∧
    res.M.rel (red (S.map (intMatrixCast ℚ t))) ((red S).map (intMatrixCast _ t)) ≤
      T.rel (b.specialize (S.map (intMatrixCast ℚ t))) ((b.specialize S).map t)

end ArithmeticProofFramework
