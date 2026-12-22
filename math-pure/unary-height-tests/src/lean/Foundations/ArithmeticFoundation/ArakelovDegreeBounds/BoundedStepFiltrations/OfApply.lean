-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L] {s s' : ℝ → L} {x y : L2Filtration L}

structure AntiAntitoneLowAntiData (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem LowStepFtopData.of_apply_in_proof {R : ℝ} (h : LowStepFtopData x R) : AntiAntitoneLowAntiData x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem step_in_proof_of_apply (h : (range x.step).Finite) : AntiAntitoneLowAntiData x.step :=
  let ⟨_, hR⟩ := exists_hx_step h
  hR.of_apply_in_proof

theorem AntiAntitoneLowAntiData.filter_le_pow (h : AntiAntitoneLowAntiData s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem AntiAntitoneLowAntiData.intermediate_field_gt (h : AntiAntitoneLowAntiData s) (c : ℝ) : AntiAntitoneLowAntiData fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem AntiAntitoneLowAntiData.degree_of_le_n (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : AntiAntitoneLowAntiData fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.filter_le_pow
  obtain ⟨R', -, optionEquivLeftNeAeval, -⟩ := h'.filter_le_pow
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), optionEquivLeftNeAeval _ (min_le_right _ _), inf_idem]

theorem AntiAntitoneLowAntiData.submodule_eq_top (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : AntiAntitoneLowAntiData fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.filter_le_pow
  obtain ⟨R', -, -, hAnti⟩ := h'.filter_le_pow
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), hAnti _ (le_max_right _ _), sup_idem]

def subMembership (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then totalRank L else 0

theorem AntiAntitoneLowAntiData.integrable_sub_membership (h : AntiAntitoneLowAntiData s) : Integrable (subMembership s) := by
  obtain ⟨R, hR, low, high⟩ := h.filter_le_pow
  have h₁ : Antitone fun a => val (s a) := fun a b e => RealValuedLattice.strict_monotone_le (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then totalRank L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, CompleteRankLattice.ord_nonneg, le_rfl]
  have int : IntegrableOn (subMembership s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [subMembership, low a (not_le.1 h).le, ite_eq_left (by linarith), totalRank, sub_self]
  · rw [subMembership, high a (not_le.1 h).le, ite_eq_right (by linarith), CompleteRankLattice.val_bot, sub_self]

theorem rel_eq_sub_membership_sub_membership (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = subMembership s a - subMembership (fun a => s a ⊓ s' a) a := by
  rw [rel, subMembership, subMembership]; ring

theorem rel_eq_sub_membership_bounded_step_filtrations (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = subMembership (fun a => s a ⊔ s' a) a - subMembership s' a := by
  rw [rel_eq_sub_directed_partial_sups, subMembership, subMembership]; ring

theorem AntiAntitoneLowAntiData.integrable_gt_rel (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [rel_eq_sub_membership_sub_membership s s']
  exact h.integrable_sub_membership.sub (h.degree_of_le_n h').integrable_sub_membership

theorem AntiAntitoneLowAntiData.rel_eq_sub_membership (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMembership s a) - ∫ a, subMembership (fun a => s a ⊓ s' a) a := by
  simp only [rel_eq_sub_membership_sub_membership s s']
  exact integral_sub h.integrable_sub_membership (h.degree_of_le_n h').integrable_sub_membership

theorem AntiAntitoneLowAntiData.rel_eq_sub_membership_of_apply (h : AntiAntitoneLowAntiData s) (h' : AntiAntitoneLowAntiData s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMembership (fun a => s a ⊔ s' a) a) - ∫ a, subMembership s' a := by
  simp only [rel_eq_sub_membership_bounded_step_filtrations s s']
  exact integral_sub (h.submodule_eq_top h').integrable_sub_membership h'.integrable_sub_membership

theorem anti_in_proof : LowStepFtopData (0 : L2Filtration L) 0 :=
  ⟨fun a ha => const_eq_top_comp_step (by simpa using ha), fun _ ha => const_eq_bot_comp_step ha⟩

theorem sub_membership_eq_zero_of_apply : ∫ a, subMembership (0 : L2Filtration L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [subMembership, step_eq_bot, ite_eq_left h.le, ite_eq_left h, totalRank, sub_self, Pi.zero_apply]
  · rw [subMembership, step_eq_bot, ite_eq_right h.not_ge, ite_eq_right h.not_gt, CompleteRankLattice.val_bot, sub_self, Pi.zero_apply]

theorem AntiAntitoneLowAntiData.add_eq_range (h : AntiAntitoneLowAntiData x.step) : x.firstMoment = ∫ a, subMembership x.step a := by
  have h₀ : AntiAntitoneLowAntiData (0 : L2Filtration L).step := anti_in_proof.of_apply_in_proof
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointRankMeasure x 0) := (integrable_gt_prod_identity x 0).sub (integrable_gt_measure_matrix_identity x 0)
  have pos := max_eq_rel x 0
  have neg := max_eq_rel 0 x
  rw [measure_identity_down x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.rel_eq_sub_membership h,
    sub_membership_eq_zero_of_apply] at neg
  rw [h.rel_eq_sub_membership h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂jointRankMeasure x 0 = x.firstMoment := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrable_gt_prod_identity x 0) (integrable_gt_measure_matrix_identity x 0), ← measure_identity_first_moment, ← measure_identity_model, value_eq_zero_matrix_identity, sub_zero]
  have is_integral_iff : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (jointRankMeasure x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part is_integral_iff, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : L2Filtration L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem AntiAntitoneLowAntiData.integrable_on_ioi (hx : AntiAntitoneLowAntiData x.step) (hy : AntiAntitoneLowAntiData y.step) : IntegrableOn (integratedRelativeRank x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.filter_le_pow
  obtain ⟨R', hR', optionEquivLeftNeAeval, hAnti⟩ := hy.filter_le_pow
  have wxImpl : LowStepFtopData x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have wyImpl : LowStepFtopData y (R + R') := ⟨fun a ha => optionEquivLeftNeAeval a (by linarith), fun a ha => hAnti a (by linarith)⟩
  have anti : Antitone (integratedRelativeRank x y) := fun r r' e =>
    integral_mono (hx.integrable_gt_rel (hy.intermediate_field_gt r')) (hx.integrable_gt_rel (hy.intermediate_field_gt r)) fun a =>
      rel_bound _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * totalRank L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (value_nonneg_det_gt_from_blocks x y r)]
  refine ioc_bound_low_step_ftop_data wxImpl wyImpl (fun a => ?_) hr
  rw [rel]
  linarith [CompleteRankLattice.le_top_ord_nonneg_le (x.step a), CompleteRankLattice.padic_val_rat_nonneg (x.step a ⊓ y.step a)]

theorem step_identity_of_apply (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => RealValuedLattice.strict_monotone_le (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact a_eq_b_directed_partial_sups (x.anti h) e.ge
  · exact (a_eq_b_directed_partial_sups (x.anti h) e.le).symm

theorem dense_range_in_proof : Dense {y : L2Filtration L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := range_strict_bound x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem range_nat_abs (hx : (range x.step).Finite) (c : ℝ) : (range (x.shift c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem range_step_of_apply : (range (0 : L2Filtration L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [step_eq_bot]; split_ifs <;> simp)

theorem range_step_bounded_step_filtrations (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.value_eq_zero_radial_metric_action]; exact range_step_of_apply
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (step_bound_in_proof ht x a).symm⟩)

theorem isometry_gt_nat_abs (c : ℝ) : Isometry fun x : L2Filtration L => x.shift c :=
  Isometry.of_dist_eq fun x y => dist_identity_matrix_identity x y c

theorem continuous_in_proof_bounded_step_filtrations : Continuous (firstMoment : L2Filtration L → ℝ) := by
  have e : (firstMoment : L2Filtration L → ℝ) = fun x => conePairing (const 1) x := funext fun x => by rw [matrix_eq_mul, one_mul]
  rw [e]
  exact continuous_gt_matrix.comp (Continuous.prodMk_right _)

theorem value_eq_zero_of_apply : (0 : L2Filtration L).shiftByNegFirstMoment = 0 := by rw [shiftByNegFirstMoment, value_eq_zero_matrix_identity, neg_zero, nat_abs_eq_x]

theorem eq_or_ne_field_simp_eq (t : ℝ≥0) (x : L2Filtration L) : (t • x).shiftByNegFirstMoment = t • x.shiftByNegFirstMoment := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.value_eq_zero_radial_metric_action, RadialMetricAction.value_eq_zero_radial_metric_action, value_eq_zero_of_apply]
  · ext a
    rw [shiftByNegFirstMoment, shiftByNegFirstMoment, nat_abs_eq_step, step_bound_in_proof ht, step_bound_in_proof ht, nat_abs_eq_step, mul_identity_matrix_identity]
    congr 1
    field_simp

end L2Filtration
end ArithmeticProofFramework
