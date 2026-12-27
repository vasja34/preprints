-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import ArithmeticFoundation.GaussianModelRealization.GaussianModels.SingleIdentityCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

inductive SubSumMatrixCases {M : FiniteMassSubmoduleSystem.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → SubSumMatrixCases B ι (⨆ k, SubmoduleSystem.Sub.columnImage (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      SubSumMatrixCases B ι ((⨆ i, SubmoduleSystem.Sub.columnImage (Pi.single i 1) (U i)) ⊓ SubmoduleSystem.Sub.comap v ⊥)

section
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem submodule_system_identity_sub_sum_matrix_cases (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (SubmoduleSystem.Sub.pi U).map t = (⨆ j, SubmoduleSystem.Sub.columnImage (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (FiniteMassSubmoduleSystem.submodule_system_identity_length (fun i j => t i ((), j)) U).symm

private theorem submodule_system_sub_gaussian_models (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    SubSumMatrixCases B ρ ((SubmoduleSystem.Sub.pi U).map t) :=
  submodule_system_identity_sub_sum_matrix_cases t U ▸ SubSumMatrixCases.sum (fun i j => t i ((), j)) U hU

private theorem submodule_system_sub_sub_sum_matrix_cases (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    SubSumMatrixCases B (Unit × J) (SubmoduleSystem.Sub.pi U ⊓ SubmoduleSystem.Sub.comap t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, SubmoduleSystem.Sub.columnImage (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = SubmoduleSystem.Sub.pi U := by
    rw [← SubmoduleSystem.Sub.matrix_eq_s (SubmoduleSystem.Sub.pi U), submodule_system_identity_sub_sum_matrix_cases, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (SubmoduleSystem.Sub.columnImage · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ SubSumMatrixCases.ker t (fun i => U i.2) fun i => hU i.2

private theorem comap_submodule_sub_sum_matrix_cases {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), SubSumMatrixCases B ρ S → KernelsElementsTheory.SingleIdentityCondition T S) {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy B ι S) :
    KernelsElementsTheory.SingleIdentityCondition T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.sub_eq_submodule_system
  exact KernelsElementsTheory.comap_submodule_gaussian_models (fun t => h _ (submodule_system_sub_gaussian_models hU t)) (fun t => h _ (submodule_system_sub_sub_sum_matrix_cases hU t)) k p

end

theorem single_identity_sub {M : FiniteMassSubmoduleSystem.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubSumMatrixCases B ι S → SubSumMatrixCases B' κ T →
      FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : SubmoduleSystem.GeneratedBy B ι S)
    (hT : SubmoduleSystem.GeneratedBy B' κ T) : FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), SubSumMatrixCases B' ρ T → KernelsElementsTheory.SingleIdentityCondition S T := fun T hT => by
    have : KernelsElementsTheory.SingleIdentityCondition T S := comap_submodule_sub_sum_matrix_cases (fun A hA => h A T hA hT) hS
    rw [KernelsElementsTheory.SingleIdentityCondition, KernelsElementsTheory.single_identity_single_identity_condition, this, mul_comm]
  rw [KernelsElementsTheory.single_identity_single_identity_condition, comap_submodule_sub_sum_matrix_cases left hT, mul_comm]

end ArithmeticProofFramework.FlatRealization
