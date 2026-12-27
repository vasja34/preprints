-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepCardinalityBound
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.OfApply

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v)
include hm hvImpl
theorem card_bound_at_top_ge (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => z ⊞₂ y i) β ≤ jd v y β + Fintype.card ρ * z.firstMoment := by
  rw [step_identity_eq_bot_lt_step hm hvImpl, step_identity_eq_bot_lt_step hm hvImpl, ← VolumeRealIooOfLeIInfTheory.card_identity_sub_le_card, add_comm, ← L2Filtration.add_identity]
  exact L2Filtration.measure_identity_integral_mono_ae_le (VolumeRealIooOfLeIInfTheory.step_bound_in_proof_sub_le_card hvImpl z y β)
theorem integral_mono_integrable_le {M' : FiniteMassSubmoduleSystem.{u} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => d.mapFiltration (y i)) β ≤ jd v y β :=
  integral_mono (integrable_in_proof_integral_congr_ae_of_forall_eq (d.mass_eq.trans hm) hvImpl _ β) (integrable_in_proof_integral_congr_ae_of_forall_eq hm hvImpl y β)
    fun _ => sub_le_sub_right (VolumeRealIooOfLeIInfTheory.trans_eq_le_sub_le_card d _) _
theorem antitone_ge {z : M.F} (hz : z.firstMoment = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => jd v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ realBlockCopies h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [box_mid_identity_eq, ← L2Filtration.add_identity_of_apply, box_mid_identity_eq, box_mid_identity_eq (y i)]
  simp only [split]
  simpa [L2Filtration.mul_identity_matrix_identity, hz] using card_bound_at_top_ge hm hvImpl (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem step_condition_bound_step_rank_integrals {z : M.F} (hz : z.firstMoment = 0) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    jd v (fun i => C.step_condition_steps_closed (ϱ • z ⊞₂ y i)) β ≤ jd v (fun i => C.step_condition_steps_closed (y i)) β := by
  have comapBoundZeroLeOneLe : ∀ x, conePairing (C.valueNonnegPolynomialLe.mapFiltration z) (C.valueNonnegPolynomialLe.mapFiltration x) = conePairing z x := fun x => C.dist_identity_cone_pairing hC (by
    rw [conePairing, dist_identity_distance_under_scaling, pow_eq_matrix, matrix_eq_pow]
    ring)
  have box : ∀ i, C.step_condition_steps_closed (ϱ • z ⊞₂ y i) = C.valueNonnegPolynomialLe.mapFiltration (ϱ • z) ⊞₂ C.step_condition_steps_closed (y i) := fun i =>
    C.valueNonnegPolynomialLe.continuous_continuous_eq (by rw [C.valueNonnegPolynomialLe.continuous_continuous_eq_lipschitz_with, matrix_identity_ideal_ind_rename_bind_data, matrix_identity_ideal_ind_rename_bind_data, comapBoundZeroLeOneLe])
  simp only [box]
  simpa [C.valueNonnegPolynomialLe.matrix_eq_finite_mass_systems, L2Filtration.mul_identity_matrix_identity, hz] using
    card_bound_at_top_ge (C.valueNonnegPolynomialLe.mass_eq.trans hm) hvImpl (C.valueNonnegPolynomialLe.mapFiltration (ϱ • z)) (fun i => C.step_condition_steps_closed (y i)) β
private theorem step_condition_bound_at_top_ge {z : M.F} (hz : z.firstMoment = 0) (sumLeMul : ∀ a, z.rankMeasure {a} = 0) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).LowStepFtopData ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, jd v (fun i => ϱ • z ⊞₂ y i) 0 ≤ jd v (fun i => C.step_condition_steps_closed (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(VolumeRealIooOfLeIInfTheory.tendsto_ge_card (κ := κ) (g := g) (ξ := ξ) C sumLeMul).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small hLamBoundBound
  linarith [VolumeRealIooOfLeIInfTheory.step_condition_le_card C hg hy hLamBoundBound hm hvImpl ξ.2, step_condition_bound_step_rank_integrals hm hvImpl hz C hC y 0 ϱ]
theorem at_top_ge {z : M.F} (hz : z.firstMoment = 0) (sumLeMul : ∀ a, z.rankMeasure {a} = 0) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      jd v (fun i => ϱ • z ⊞₂ y i) β ≤ jd v (fun i => C.step_condition_steps_closed (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).shift (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).truncate n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => L2Filtration.tendsto_gt_dist_low_step_ftop_data (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.grImpl.mass = 1 := C.valueNonnegPolynomialLe.mass_eq.trans hm
  have hStepConditionBound : jd v (fun i => C.step_condition_steps_closed ((x i).truncate n)) 0 - jd v (fun i => C.step_condition_steps_closed (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).truncate n) := by
    refine (le_abs_self _).trans ((sub_le_dist_step_rank_integrals hm' hvImpl _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.app_gt, dist_comm] using C.valueNonnegPolynomialLe.lipschitz_with_in_proof_lipschitz_with.dist_le_mul (x i) ((x i).truncate n)
  filter_upwards [step_condition_bound_at_top_ge hm hvImpl hz sumLeMul C hC (fun i => L2Filtration.low_ite_eq_left (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have is_open_mem_target : jd v (fun i => ϱ • z ⊞₂ x i) 0 - jd v (fun i => ϱ • z ⊞₂ (x i).truncate n) 0 ≤
      ∑ i, dist (x i) ((x i).truncate n) := by
    refine (le_abs_self _).trans ((sub_le_dist_step_rank_integrals hm hvImpl _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using dist_bound (ϱ • z) (x i) (ϱ • z) ((x i).truncate n)
  have raise : jd v (fun i => ϱ • z ⊞₂ y i) β = jd v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [nat_abs_identity_integral_congr_ae_of_forall_eq hm hvImpl _ β, x, box_mid_identity_eq (ϱ • z), L2Filtration.nat_abs_identity_is_closed_membership]
  have hStepConditionIdentityAtTopGe : jd v (fun i => C.step_condition_steps_closed (y i)) β = jd v (fun i => C.step_condition_steps_closed (x i)) 0 := nat_abs_identity_integral_congr_ae_of_forall_eq hm' hvImpl _ β
  linarith
end

end ArithmeticProofFramework
