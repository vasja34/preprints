-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.MaxBound
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

variable {x x' : L2Filtration L}

theorem measure_iff : IsOpposite x x' ↔ ∀ᵐ p ∂jointRankMeasure x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : L2Filtration L).rankMeasure, a ∈ Icc (-0 : ℝ) 0 :=
      a_mem_icc (const_eq_top_comp_step (by simp)) fun a ha => const_eq_bot_comp_step ha
    rw [← h, measure_identity_is_closed_membership] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine iff_dist_eq_zero_dist_identity.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [pow_eq_integral, measure_identity_is_closed_membership, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem measure_identity_value_eq_zero (h : IsOpposite x x') : jointRankMeasure x x' = x.rankMeasure.map fun a => (a, -a) := by
  rw [← map_fst_joint_rank_measure x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [measure_iff.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem neg_identity (h : IsOpposite x x') : x'.rankMeasure = x.rankMeasure.map Neg.neg := by
  rw [← map_snd_joint_rank_measure x x', measure_identity_value_eq_zero h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem neg_identity_integral_map_eq (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := by
  rw [firstMoment, neg_identity h, integral_map (by fun_prop) (by fun_prop), integral_neg, firstMoment]

theorem step_eq_real (h : IsOpposite x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.rankMeasure.real (Icc a b) := by
  rw [← joint_rank_measure_ici_prod_ici, measure_identity_value_eq_zero h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem step_bound_in_proof_value_eq_zero (h : IsOpposite x x') (a : ℝ) : totalRank L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.rankMeasure.real (Iic a) := by
    rw [← rank_measure_ici_eq_val_step, neg_identity h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.rankMeasure) (Iio_subset_Iic_self (a := a))
  rw [real_eq_step_mem_lp_gt_measure] at this
  linarith

theorem step_eq_bot_value_eq_zero (h : IsOpposite x x') {a b : ℝ} (hab : x.rankMeasure (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  CompleteRankLattice.a_eq_bot (by rw [step_eq_real h, Measure.real, hab, ENNReal.toReal_zero])

private theorem add_identity_value_eq_zero {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← RealValuedLattice.val_sup_add_val_inf, h, CompleteRankLattice.val_bot, add_zero]

theorem is_compl_step_value_eq_zero (h : IsOpposite x x') {a : ℝ} (ha : x.rankMeasure {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have finSuccEquivGtScalarColumnImage := step_eq_bot_value_eq_zero h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq finSuccEquivGtScalarColumnImage (CompleteRankLattice.a_eq_top (by rw [add_identity_value_eq_zero finSuccEquivGtScalarColumnImage]; exact step_bound_in_proof_value_eq_zero h a))

theorem is_compl_mem_ioi_value_eq_zero (h : IsOpposite x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have finSuccEquivGtScalarColumnImage : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    step_eq_bot_value_eq_zero h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (CompleteRankLattice.a_eq_top ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', CompleteRankLattice.inf_le_inf_left_rel_bound_eq dir]
    exact iSup_eq_bot.2 fun b => by simpa using finSuccEquivGtScalarColumnImage (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine u_le_v_deg_identity_top_identity_gt (f := fun _ => totalRank L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_gt_step x a).const_add _)
    have h₁ := add_identity_value_eq_zero (finSuccEquivGtScalarColumnImage c hc)
    have h₂ := strict_monotone_le (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [step_bound_in_proof_value_eq_zero h c]

private theorem measure_in_proof_value_eq_zero {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂jointRankMeasure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (jointRankMeasure x x').real (Ici a ×ˢ Ici b) = 0 := by rw [joint_rank_measure_ici_prod_ici, h.inf_eq_bot, CompleteRankLattice.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (jointRankMeasure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := jointRankMeasure x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, measure_eq_step_mem_lp_gt_measure, measure_eq_step_l2_filtrations,
      ← add_identity_value_eq_zero h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, measure_identity_mem_lp_gt_measure, totalRank, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem matrix_in_proof_shift_is_compl {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine measure_iff.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => measure_in_proof_value_eq_zero (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem measurable_mono (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hφ' : PrimesPminLogPminData fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := by
  have measurableGtENNReal : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [measure_iff, measure_identity_step_eq_indicator, ae_map_iff measurableGtENNReal.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [measure_iff.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem value_eq_zero_cat0_geometry (x : L2Filtration L) : ∀ᵐ a, x.rankMeasure {a} = 0 := by
  have count : {a | 0 < x.rankMeasure {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
