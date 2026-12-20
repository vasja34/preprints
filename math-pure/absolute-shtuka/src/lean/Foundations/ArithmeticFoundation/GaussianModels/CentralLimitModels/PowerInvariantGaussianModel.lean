-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.NonemptyRepresentedGaussianModelOfSeed
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.CastGtNeSec

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

def MatrixOfFnCondition (f : ColumnFunctional MixedAlphabetIndex) : Prop :=
  ∀ {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (β : κ → ℝ), GaussianRealCondition v → (∀ i j, (x i j).IsFiltrationOn (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => PartitionPath.listSum (List.ofFn (x i)), β⟩

structure PowerInvariantGaussianModel extends RepresentedGaussianModel where
  normal : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → ∃ p q r, ∀ a b,
    FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b
  powerInvariant_J : MatrixOfFnCondition J
  powerInvariant_prime : ∀ ℓ, ℓ.Prime → MatrixOfFnCondition (Δ ℓ)

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) (W : ℕ → PosMoveAddData) (𝒰 : Ultrafilter ℕ)
def IsAdmissibleTendstoCondition (J : ColumnFunctional MixedAlphabetIndex) (Δ : ℕ → ColumnFunctional MixedAlphabetIndex) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ), s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration →
    Tendsto (fun i => P.J (s.mapLabels (W i).matrixBlockCopies)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.mapLabels (W i).matrixBlockCopies)) 𝒰 (𝓝 (Δ ℓ s))
end RepresentedGaussianModel

end ArithmeticProofFramework
