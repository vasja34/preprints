-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SSupIdentity
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.UniformDyadicSamples
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open RadialMetricAction

abbrev MoveCarrier (E : Finset ℝ) : Type := Bool ⊕ E

abbrev MoveCarrierLocal (ρ κ : Type) (I : Finset BinaryIndex) (j : ℕ) : Type := (κ ⊕ ρ) × OnePointZModCondition I j

variable {ρ κ : Type}

def inlLab (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ) (ω : UniformDyadicSample I j) :
    MoveCarrier E → MoveCarrierLocal ρ κ I j
  | .inl false => (.inl i, ω.lab ⊥)
  | .inl true => (.inr r, ω.lab ⊥)
  | .inr e => (.inl i, ω.lab (s.x i e))

def tendstoGtElimDistinct [Fintype ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ)
    (z : MoveCarrier E → MoveCarrierLocal ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : UniformDyadicSample I j, if z = inlLab s I E j r i ω then (s.v r i : ℚ) else 0

def inlInrLocal (E : Finset ℝ) (j : ℕ) (L : ℝ) : MoveCarrier E → EuclideanPlane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * derivMemW j, 0]

def inlLocal (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : MoveCarrier E → MoveCarrierLocal ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - ioiLogUniv (s.x i) I j
  | _, _ => 0

def cardSSup [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex)
    (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ * (φ.sSupGNonnegSSup (tendstoGtElimDistinct s I E j) (inlLocal s I E j) - L * (Real.log (Fintype.card ρ) + submoduleRatFunc I j))

def filterFlatEvaluations : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def LocalImpl (I : Finset BinaryIndex) (E : Finset ℝ) (x : PartitionPath BinaryIndex) : Prop := x.IsNonnegativeFiltration ∧ x.IsFiltrationOn I ∧ RenamingConditionUniformDyadicSamples x E

structure FlatMassMoveMoveData (dualNumber : Flat) where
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
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ),
    s.IsAdmissible (LocalImpl I E) →
    Tendsto (fun p : ℕ × ℕ => cardSSup (polynomialGNonneg dualNumber.toTensorValuation (inlInrLocal E p.2 p.1)) s I p.2 p.1) filterFlatEvaluations
      (𝓝 (integratedColumnRank F s))

end ArithmeticProofFramework.FlatRealization
