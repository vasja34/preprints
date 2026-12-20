-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.Closed
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

structure GaussianSeedModel (N : Type) [CoordinateAlphabet N] [DecidableEq N] where
  M : FiniteMassSubmoduleSystem.{0} ℚ
  mass : M.mass = 1
  F : PartitionPath N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath N) (a : κ → ℝ)
    (g : Equiv.Perm (SampleSpace N)), (∀ i, (x i).IsNonnegativeFiltration) → IsRenaming g →
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (F (x i)).step (a i))
  normal : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration F
  add : ∀ (I I' : Finset N) (x x' : PartitionPath N), x.IsNonnegativeFiltration → x'.IsNonnegativeFiltration → x.IsFiltrationOn I → x'.IsFiltrationOn I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration F
  Δ : ℕ → ColumnFunctional N
  primeDefectAxioms : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank F) Δ

def BinaryGaussianModel.toSeedModel (m : BinaryGaussianModel) : GaussianSeedModel BinaryIndex :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.primeDefectAxioms⟩

structure RepresentsColumnFunctional (Q : PartitionPath N → Prop) (J : ColumnFunctional N) (M : FiniteMassSubmoduleSystem.{0} ℚ) (F : PartitionPath N → M.F) : Prop where
  mass : M.mass = 1
  zero : F PartitionPath.zero = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q → integratedColumnRank F s = J s

def subStepRankIntegrals {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def subRepresentsColumnFunctional {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end ArithmeticProofFramework
