-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.IntegralSubmoduleSystems.IntegralModelReduction.FoundationsLemmas
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.LocalResolutionDataNeZero
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.DepSubalgebraEndDegreeDepData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

structure ClosedSubUZeroData (Q : PartitionPath N → Prop) (f : ColumnFunctional N) where
  T : ClosedSubmoduleSystem
  U : PartitionPath N → T.Sub Unit
  U_zero : U PartitionPath.zero = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toLatticeSystem.GeneralPositionImpl fun p : {x // Q x} × ℝ => T.scale p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q →
    T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim s.v fun i => T.scale (-s.β i) (U (s.x i))) = f s

structure BGtIsAdmissibleSubData (Q : PartitionPath N → Prop) (J f : ColumnFunctional N) : Prop where
  b_gt : ColumnFunctionalAxioms Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q → f s ≤ J s

variable {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
theorem GaussianFunctionalAxioms.comap_algebra_map (h : GaussianFunctionalAxioms Q J Δ) : BGtIsAdmissibleSubData Q J J := ⟨h.columnFunctionalAxioms, fun _ _ => le_rfl⟩
theorem GaussianFunctionalAxioms.let_ib_gt (h : GaussianFunctionalAxioms Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : BGtIsAdmissibleSubData Q J (Δ ℓ) :=
  ⟨h.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ, h.primeDefectAxioms.le ℓ hℓ⟩

def ValuationBoundCondition (Q : PartitionPath N → Prop) (f : ColumnFunctional N) : Prop :=
  ∀ (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ), Q x → Q x' → PartitionPath.OnCommonChain I x x' →
    f (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f)
def subGrpOver (x : PartitionPath N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.scale (Real.exp t * β) (R.U (x.dilate (Real.exp t)))
def mvPolynomialEqLam (x : PartitionPath N) (β : ℝ) : R.T.Sub Unit := R.T.subClosedSubmoduleSystem (Set.range (R.subGrpOver x β))
def subSubUZero {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  SubmoduleSystem.Sub.isUnitGtElim s.v fun i => R.mvPolynomialEqLam (s.x i) (b - s.β i)

end ClosedSubUZeroData

end ArithmeticProofFramework
