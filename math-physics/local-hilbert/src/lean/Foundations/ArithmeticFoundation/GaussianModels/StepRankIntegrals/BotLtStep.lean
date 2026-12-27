-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MatrixEqInl
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FromColsISupSumTheory
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem step_gt_bot_lt_step (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    IsL2Filtration fun b => columnSpan v fun i => (y i).step (b - β i) :=
  L2Filtration.step_gt_step_rank_integrals (monotone_in_proof_matrix_eq_inl v) (top_identity_imp hvImpl) (le_bot_iff_s_bound v) (sub_le_sum_matrix_eq_inl v)
    fun i => (y i).shift (β i)

def subBotLtStep (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) : L2Filtration (M.Sub ρ) :=
  L2Filtration.ofIsL2Filtration (fun b => columnSpan v fun i => (y i).step (b - β i)) (step_gt_bot_lt_step hvImpl y β)

theorem step_identity_step_rank_integrals (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (subBotLtStep hvImpl y β).step b = columnSpan v fun i => (y i).step (b - β i) := rfl

theorem step_iff_submodule_system (hvImpl : GaussianRealCondition v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (subBotLtStep hvImpl y β).step b ≤ S ↔ ∀ i, SubmoduleSystem.Sub.columnImage (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem sub_eq_card_bot_lt_step (hm : M.mass = 1) : totalRank (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass

theorem step_identity_bot_lt_step (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    stepCard v y β = fun b => val ((subBotLtStep hvImpl y β).step b) - if b < 0 then totalRank (M.Sub ρ) else 0 := by
  rw [sub_eq_card_bot_lt_step hm]
  rfl

theorem step_identity_eq_bot_lt_step (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    jd v y β = (subBotLtStep hvImpl y β).firstMoment := by
  rw [jd, step_identity_bot_lt_step hm hvImpl, L2Filtration.step_identity_step_gt]

theorem add_eq_nat_abs (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    subBotLtStep hvImpl y (fun i => β i + c) = (subBotLtStep hvImpl y β).shift c := by
  ext1
  funext b
  simp only [step_identity_step_rank_integrals, L2Filtration.nat_abs_eq_step, sub_sub, add_comm c]

theorem mul_identity_bot_lt_step (hvImpl : GaussianRealCondition v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    subBotLtStep hvImpl (fun i => ξ • y i) (fun i => ξ * β i) = ξ • subBotLtStep hvImpl y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [step_identity_step_rank_integrals, RadialMetricAction.value_eq_zero_radial_metric_action, NNReal.coe_zero, zero_mul, sub_zero, L2Filtration.step_eq_bot]
    split_ifs
    exacts [top_identity_imp hvImpl, le_bot_iff_s_bound v]
  · simp only [step_identity_step_rank_integrals, L2Filtration.step_bound_in_proof h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem step_bound_in_proof_bot_lt_step (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (subBotLtStep hvImpl y fun i => s * β i + t * β' i).step c ≤
      (s • subBotLtStep hvImpl y β ⊞₂ t • subBotLtStep hvImpl y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [L2Filtration.step_eq_icc]
  refine le_iInf₂ fun c' hc' => (step_iff_submodule_system hvImpl).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [L2Filtration.step_bound_in_proof hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (step_iff_submodule_system hvImpl (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [L2Filtration.step_bound_in_proof ht]
    refine le_trans (SubmoduleSystem.Sub.scalar_column_image_inclusion _ ((y i).anti ?_)) ((step_iff_submodule_system hvImpl).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end ArithmeticProofFramework
