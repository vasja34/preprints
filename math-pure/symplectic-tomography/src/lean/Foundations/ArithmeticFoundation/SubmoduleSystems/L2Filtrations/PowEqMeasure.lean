-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem measure_eq_enn_real (x y : L2Filtration L) (a b : ℝ) :
    jointRankMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := jointRankMeasure x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, measure_eq_step_mem_lp_gt_measure, joint_rank_measure_ici_prod_ici] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_gt_rel (x y : L2Filtration L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => RealValuedLattice.strict_monotone_le (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    RealValuedLattice.strict_monotone_le (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem e_nn_real_identity_l2_filtrations (x y : L2Filtration L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointRankMeasure x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := jointRankMeasure x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← measure_eq_enn_real]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem mem_lp_gt_measure_pow_eq_measure (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointRankMeasure x y) :=
  (mem_lp_gt_measure x y).sub (mem_lp_gt_measure_l2_filtrations x y)

theorem integrable_gt_max_pow_eq_measure (x y : L2Filtration L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (jointRankMeasure x y) :=
  (((mem_lp_gt_measure_pow_eq_measure x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem e_nn_real_identity_pow_eq_measure (x y : L2Filtration L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointRankMeasure x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_gt_max_pow_eq_measure x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_gt_rel (x y : L2Filtration L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_gt_rel x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => rel_nonneg _ _), e_nn_real_identity_l2_filtrations, ← e_nn_real_identity_pow_eq_measure]
  exact ENNReal.ofReal_lt_top

theorem value_nonneg_det_gt_from_blocks (x y : L2Filtration L) (r : ℝ) : 0 ≤ integratedRelativeRank x y r := integral_nonneg fun _ => rel_nonneg _ _

theorem e_nn_real_identity_matrix_z_mod (x y : L2Filtration L) (r : ℝ) :
    ENNReal.ofReal (integratedRelativeRank x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_gt_rel x y r) (.of_forall fun _ => rel_nonneg _ _)

theorem max_identity_det_gt_from_blocks (x y : L2Filtration L) (r : ℝ) : integratedRelativeRank x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (value_nonneg_det_gt_from_blocks x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [e_nn_real_identity_matrix_z_mod, e_nn_real_identity_l2_filtrations]
  exact (e_nn_real_identity_pow_eq_measure x y r).symm

theorem antitone_in_proof_det_gt_from_blocks (x y : L2Filtration L) : Antitone (integratedRelativeRank x y) := fun r r' h =>
  integral_mono (integrable_gt_rel x y r') (integrable_gt_rel x y r) fun a =>
    rel_bound _ (y.anti (sub_le_sub_left h a))

theorem ioi_eq_enn_real_pow_eq_measure (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_gt_max_l2_filtrations (x y : L2Filtration L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (jointRankMeasure x y) :=
  (mem_lp_gt_measure_pow_eq_measure x y).pos_part.integrable_sq.div_const 2

theorem ioi_eq_enn_real_l2_filtrations (x y : L2Filtration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRelativeRank x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointRankMeasure x y) := by
  simp only [e_nn_real_identity_matrix_z_mod, e_nn_real_identity_l2_filtrations]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_gt_max_l2_filtrations x y) (.of_forall fun p => by positivity)]
  simp only [ioi_eq_enn_real_pow_eq_measure]

theorem integrable_on_ioi (x y : L2Filtration L) : IntegrableOn (integratedRelativeRank x y) (Ioi 0) := by
  refine ⟨(antitone_in_proof_det_gt_from_blocks x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (value_nonneg_det_gt_from_blocks x y)), ioi_eq_enn_real_l2_filtrations]
  exact ENNReal.ofReal_lt_top

theorem ioi_eq_max_pow_eq_measure (x y : L2Filtration L) :
    ∫ r in Ioi (0:ℝ), integratedRelativeRank x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointRankMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (value_nonneg_det_gt_from_blocks x y)) (integral_nonneg fun p => by positivity),
    ← ioi_eq_enn_real_l2_filtrations, ofReal_integral_eq_lintegral_ofReal (integrable_on_ioi x y) (.of_forall (value_nonneg_det_gt_from_blocks x y))]

theorem pow_eq_ioi (x y : L2Filtration L) :
    l2Dist x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), integratedRelativeRank x y r) + ∫ r in Ioi (0:ℝ), integratedRelativeRank y x r) := by
  rw [l2Dist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (value_nonneg_det_gt_from_blocks _ _ _) (value_nonneg_det_gt_from_blocks _ _ _))),
    integral_add (integrable_on_ioi x y) (integrable_on_ioi y x)]

theorem pow_eq_measure (x y : L2Filtration L) : l2Dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y := by
  have int := integrable_gt_max_l2_filtrations y x
  rw [measure_identity_down x y] at int
  have is_integral_iff : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (jointRankMeasure x y) := int.comp_measurable measurable_swap
  rw [pow_eq_ioi, ioi_eq_max_pow_eq_measure, ioi_eq_max_pow_eq_measure, measure_identity_down x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_gt_max_l2_filtrations x y) is_integral_iff, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end ArithmeticProofFramework.IntegrableSqMeasureTheory
