-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def GaussianRealCondition [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def stepCard (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def jd (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, stepCard v y β b

theorem submodule_system_identity_gaussian_real_sub (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : columnSpan v U = SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast K v) U :=
  (FiniteMassSubmoduleSystem.submodule_system_identity_general_position (intMatrixCast K v) U).symm

def gaussianRealReal (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def subGaussianRealSub {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end ArithmeticProofFramework
