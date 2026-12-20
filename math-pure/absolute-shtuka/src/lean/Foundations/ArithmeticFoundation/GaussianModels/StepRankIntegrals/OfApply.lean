-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem PrimesPminLogPminData.low_int {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : PrimesPminLogPminData φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem mul_gt_of_apply (t : ℝ≥0) : PrimesPminLogPminData fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem add_identity_of_apply (x V : L2Filtration L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [box_mid_identity_eq, box_mid_identity_eq x, box_mid_identity_eq x, max_min_eq t (mul_gt_of_apply t), max_min_eq s (mul_gt_of_apply s),
    add_identity_is_closed_membership _ _ _ _ (e ▸ mul_gt_of_apply (s + t)), max_min_eq (s + t) (mul_gt_of_apply _)]
  simp only [e]

theorem dist_bound_primes_pmin_log_pmin_data {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : L2Filtration L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : PrimesPminLogPminData fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.rank_le_pow
    obtain ⟨C', hC'⟩ := (mul_gt_of_apply K).rank_le_pow
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : L2Filtration L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [box_mid_identity_eq z (comp φ hφ V), add_identity_is_closed_membership _ _ _ _ (e ▸ mul_gt_of_apply K), box_mid_identity_eq z,
      max_min_eq K (mul_gt_of_apply K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using dist_bound (comp _ hρ V) _ (comp _ hρ V) _

def of_applyInProof (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def maxMinOfApply (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem monotone_of_apply : Monotone (of_applyInProof s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem of_apply_le_card (a : ℝ) : |of_applyInProof s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem of_apply_step_rank_integrals : PrimesPminLogPminData (of_applyInProof s ρ) := .low_int (monotone_of_apply s ρ) (of_apply_le_card s ρ)

theorem of_apply_bound {g a : ℝ} (hg : g ∈ s) (h : a < g) : of_applyInProof s ρ a + ρ ≤ of_applyInProof s ρ g := by
  classical
  rw [of_applyInProof, of_applyInProof, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := monotone_of_apply (s.erase g) ρ h.le
  simp only [of_applyInProof] at this
  linarith

theorem max_min_le_card (n : ℕ) (a : ℝ) : |maxMinOfApply s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem max_min_of_apply (n : ℕ) : PrimesPminLogPminData (maxMinOfApply s ρ n) :=
  .low_int (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (max_min_le_card s ρ n)

theorem monotone_gt_card (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - maxMinOfApply s ρ n a := by
  intro a b h
  have projIccZeroLeOne : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : maxMinOfApply s ρ n b - maxMinOfApply s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [maxMinOfApply, maxMinOfApply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((projIccZeroLeOne _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem tendsto_gt_max_min (a : ℝ) : Tendsto (fun n => maxMinOfApply s ρ n a) atTop (𝓝 (of_applyInProof s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendsto_gt_max_min_of_apply (V : L2Filtration L) :
    Tendsto (fun n => comp _ (max_min_of_apply s ρ n) V) atTop (𝓝 (comp _ (of_apply_step_rank_integrals s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (maxMinOfApply s ρ n a - of_applyInProof s ρ a) ^ 2 ∂V.rankMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((max_min_of_apply s ρ n).mono.measurable.sub (monotone_of_apply s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [max_min_le_card s ρ n a, of_apply_le_card s ρ a])) 2
    · simpa using ((tendsto_gt_max_min s ρ a).sub_const (of_applyInProof s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← dist_eq_integral _ _ (max_min_of_apply s ρ _) (of_apply_step_rank_integrals s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendsto_gt_at_top_of_apply {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((continuous_gt.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem dist_ge_of_apply (V x y : L2Filtration L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (of_apply_step_rank_integrals s ρ) V) (y ⊞₂ comp _ (of_apply_step_rank_integrals s ρ) V) := by
  refine ge_of_tendsto' (((tendsto_gt_max_min_of_apply s ρ V).tendsto_gt_at_top_of_apply x).dist ((tendsto_gt_max_min_of_apply s ρ V).tendsto_gt_at_top_of_apply y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (dist_bound_primes_pmin_log_pmin_data _ (monotone_gt_card s ρ n) V x y)

theorem step_bound_in_proof_primes_pmin_log_pmin_data {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem step_bound_in_proof_step_rank_integrals {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem step_bound_in_proof_of_apply {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (step_bound_in_proof_primes_pmin_log_pmin_data hφ V g).trans ((comp φ hφ V).anti h))
    fun h => step_bound_in_proof_step_rank_integrals hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem c_le_step {x Z : L2Filtration L} {A α β : ℝ} (hx : LowStepFtopData x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (completionIdentity : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((step_bound_in_proof_sq_eq_sq_value_nonneg_le x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [step_eq_icc]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem step_le_of_apply {x : L2Filtration L} {A : ℝ≥0} (hx : LowStepFtopData x A) (V : L2Filtration L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (of_apply_step_rank_integrals s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (of_apply_step_rank_integrals s (2 * A)) V).step t ≤ V.step g := by
  refine c_le_step hx (α := of_applyInProof s (2 * A) g - 2 * A) (step_bound_in_proof_primes_pmin_log_pmin_data _ V g)
    (fun a ha => step_bound_in_proof_step_rank_integrals _ V fun b hb => ?_) (by simp) t
  have := of_apply_bound s (2 * A) hg hb
  push_cast at this
  linarith
end L2Filtration

end ArithmeticProofFramework
