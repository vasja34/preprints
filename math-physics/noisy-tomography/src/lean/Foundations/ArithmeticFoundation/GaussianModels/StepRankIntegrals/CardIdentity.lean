-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.Closed
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SubLeCard
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SkelGaussSumVertexParData
open RadialMetricAction FromColsISupSumTheory
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 matrixSubCardIdentity : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem card_identity_step_rank_integrals (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (h : M.Indep 𝒲 matrixSubCardIdentity) (c : SubmoduleSystem.ClosedImpl 𝒲)
    (c' : SubmoduleSystem.ClosedImpl matrixSubCardIdentity) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ matrixSubCardIdentity Unit)
    (β : κ → ℝ) : jd v (fun i => y i ⊞₂ z) β = jd v y β + Fintype.card ρ * z.firstMoment := by
  refine le_antisymm (by simpa only [box_mid_identity_eq z] using card_bound_at_top_ge hm hvImpl z y β) ?_
  rw [step_identity_eq_bot_lt_step hm hvImpl, step_identity_eq_bot_lt_step hm hvImpl, ← VolumeRealIooOfLeIInfTheory.card_identity_sub_le_card, ← L2Filtration.add_identity]
  refine L2Filtration.measure_identity_integral_mono_ae_le (L2Filtration.step_bound_in_proof_add_identity fun a b => ?_)
  rw [step_identity_step_rank_integrals, step_identity_step_rank_integrals, FiniteMassSubmoduleSystem.step_identity_finite_mass_submodule_system_sub, submodule_system_identity_gaussian_real_sub, ← h.submodule_system_identity_closed c c' _ (fun i => hy i _) (hz b),
    ← submodule_system_identity_gaussian_real_sub]
  refine monotone_in_proof_matrix_eq_inl v fun i => ?_
  rw [add_sub_right_comm]
  exact L2Filtration.step_bound_in_proof_sq_eq_sq_value_nonneg_le _ _ _ _

end ArithmeticProofFramework.SkelGaussSumVertexParData
