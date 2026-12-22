-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SubLeCard
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
open RadialMetricAction FromColsISupSumTheory FiniteMassSubmoduleSystem
universe u

section BoundCondition
variable {L : Type*} [CompleteRankLattice L] {Z y : L2Filtration L} {ξ : ℝ}

theorem step_bound_in_proof_step_cardinality_bound (hy : y.LowStepFtopData ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := L2Filtration.step_bound_in_proof_sq_eq_sq_value_nonneg_le Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem step_bound_in_proof_low_step_ftop_data (hy : y.LowStepFtopData ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine L2Filtration.step_bound_in_proof_add_identity (z := Z.shift ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def cardBound (z : L2Filtration L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem card_bound_nonneg (z : L2Filtration L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cardBound z g r :=
  sub_nonneg.2 (L2Filtration.strict_monotone_le (z.anti (by linarith)))

theorem tendsto_card_bound {z : L2Filtration L} {g : ℝ} (sumLeMul : z.rankMeasure {g} = 0) : Tendsto (cardBound z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.continuous_at_gt_step sumLeMul).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end BoundCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.SubAntiAntitoneCastSuccLeSuccData) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).LowStepFtopData ξ)
  {ϱ : ℝ≥0} (hLamBoundBound : ϱ ≠ 0)
include hg hy hLamBoundBound

omit [Fintype κ] in
theorem step_bound_in_proof_sign_identity {b : ℝ} (j : Fin (C.n + 1)) (signIdentity : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [L2Filtration.step_bound_in_proof hLamBoundBound, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hLamBoundBound)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (step_bound_in_proof_step_cardinality_bound (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => signIdentity ⟨h, l⟩
    exact .inr fun i => (step_bound_in_proof_low_step_ftop_data (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem step_le_ioo (hvImpl : GaussianRealCondition v) (hξ : 0 ≤ ξ) (b : ℝ) :
    rank (columnSpan v fun i => (ϱ • z ⊞₂ y i).step b) - rank (columnSpan v fun i => C.subFiniteMassSystems Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 hLamBoundBound.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (card_bound_nonneg z _ (by positivity))) b
  by_cases is_open_mem_target : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := is_open_mem_target
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine sub_le_card_step_rank_integrals hvImpl C (fun i => le_trans ?_ (step_bound_in_proof_step_cardinality_bound (hy i) b))
      (fun i => (step_bound_in_proof_low_step_ftop_data (hy i) b).trans ?_) fun k => ?_
    · rw [L2Filtration.step_bound_in_proof hLamBoundBound]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [L2Filtration.step_bound_in_proof hLamBoundBound]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [le_antisymm_image_gt hvImpl C fun j => step_bound_in_proof_sign_identity C hg hy hLamBoundBound j fun hj => is_open_mem_target ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem step_condition_le_card (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (hξ : 0 ≤ ξ) :
    jd v (fun i => ϱ • z ⊞₂ y i) 0 - jd v (fun i => C.step_condition_steps_closed (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) := by
  have int := integrable_in_proof_integral_congr_ae_of_forall_eq hm hvImpl (fun i => ϱ • z ⊞₂ y i) 0
  have is_integral_iff := integrable_in_proof_integral_congr_ae_of_forall_eq (C.valueNonnegPolynomialLe.mass_eq.trans hm) hvImpl (fun i => C.step_condition_steps_closed (ϱ • z ⊞₂ y i)) 0
  have contDiffEqFderiv : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [jd, jd, ← integral_sub int is_integral_iff]
  refine le_of_le_of_eq (integral_mono (int.sub is_integral_iff) (integrable_finsetSum Finset.univ fun j _ => contDiffEqFderiv j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact step_le_ioo C hg hy hLamBoundBound hvImpl hξ b
  · rw [integral_finsetSum _ fun j _ => contDiffEqFderiv j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy hLamBoundBound [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_ge_card (sumLeMul : ∀ a, z.rankMeasure {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * cardBound z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendsto_card_bound (sumLeMul (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
