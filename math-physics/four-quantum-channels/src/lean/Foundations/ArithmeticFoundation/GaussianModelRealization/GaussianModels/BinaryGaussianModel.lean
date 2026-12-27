-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

open Classical in
def SubmoduleSystem.Sub.rectProd {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (SubmoduleSystem.Sub.pi fun _ : κ => S) ⊓
    (SubmoduleSystem.Sub.pi fun _ : ι => T).comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {K : Type} [Field K]

def columnSpan {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, SubmoduleSystem.Sub.columnImage (fun j => (v j i : K)) (U i)

open Classical in
def integratedColumnRank {M : FiniteMassSubmoduleSystem.{u} K} (F : PartitionPath N → M.F) : ColumnFunctional N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def stepSubspacesOn {M : FiniteMassSubmoduleSystem.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.IsFiltrationOn I ∧ U = (F x).step a}

def IndependentRanksMultiply {M : FiniteMassSubmoduleSystem.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I) ι S → SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I') κ T →
    FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T

def HasGaussianChainLaw {M : FiniteMassSubmoduleSystem.{u} K} (Q : PartitionPath N → Prop) (F : PartitionPath N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : PartitionPath N), Q x → Q x' → PartitionPath.OnCommonChain I x x' → ∀ p q r : ℝ,
    p ^ 2 = PartitionPath.entropyProfilePairing I x x → p * q = PartitionPath.entropyProfilePairing I x x' →
    q ^ 2 + r ^ 2 = PartitionPath.entropyProfilePairing I x' x' →
    ∀ a b, FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b

open RadialMetricAction in
structure BinaryGaussianModel where
  M : FiniteMassSubmoduleSystem.{0} ℚ
  mass : M.mass = 1
  F : PartitionPath BinaryIndex → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (SampleSpace BinaryIndex)), (∀ i, (x i).IsNonnegativeFiltration) → IsRenaming g →
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (F (x i)).step (a i))
  normal : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration F
  add : ∀ (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex), x.IsNonnegativeFiltration → x'.IsNonnegativeFiltration → x.IsFiltrationOn I → x'.IsFiltrationOn I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration F
  Δ : ℕ → ColumnFunctional BinaryIndex
  primeDefectAxioms : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank F) Δ

def HasBinaryGaussianModel : Prop := Nonempty BinaryGaussianModel

end ArithmeticProofFramework
