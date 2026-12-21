-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

private theorem step_eq_volume (x : L2Filtration L) : (fun a => val (x.step a) - if a ≤ 0 then totalRank L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then totalRank L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

theorem integrable_gt_step_step_gt (x : L2Filtration L) : Integrable fun a => val (x.step a) - if a < 0 then totalRank L else 0 := by
  refine Integrable.congr ?_ (step_eq_volume x)
  simpa only [top_inf_eq, totalRank] using integrable_gt_step ⊤ x

theorem step_identity_step_gt (x : L2Filtration L) : x.firstMoment = ∫ a, (val (x.step a) - if a < 0 then totalRank L else 0) := by
  rw [← integral_congr_ae (step_eq_volume x)]
  simpa only [top_inf_eq, totalRank, top_eq_const, matrix_eq_mul, one_mul] using step_identity_deg_identity_top_identity_gt ⊤ x

theorem measure_identity_integral_mono_ae_le {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) : x.firstMoment ≤ y.firstMoment := by
  rw [measure_identity_first_moment x y, measure_identity_model x y]
  exact integral_mono_ae (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y) (null_ici_le h)

theorem integrable_gt_rel_step_gt (x y : L2Filtration L) : Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => strict_monotone_le (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => strict_monotone_le (inf_le_inf (x.anti h) (y.anti h))
  refine ((integrable_gt_step_step_gt x).abs.add (integrable_gt_step_step_gt y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rel_nonneg _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := rel_bound_enn_real (le_top : x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a) - totalRank L)
    rw [rel, totalRank] at *
    linarith [abs_nonneg (val (x.step a) - val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), padic_val_rat_nonneg (x.step a ⊓ y.step a)]

theorem rel_le_dist_step_gt (hm : totalRank L = 1) (x y : L2Filtration L) : ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have : IsProbabilityMeasure (jointRankMeasure x y) := isProbabilityMeasure_iff_real.2 (by rw [measure_identity_mem_lp_gt_measure, hm])
  have mem : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointRankMeasure x y) := (mem_lp_gt_measure x y).sub (mem_lp_gt_measure_l2_filtrations x y)
  have var := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => |p.1 - p.2|) (jointRankMeasure x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← dist_sq_eq_integral_sq_sub] at var
  rw [← max_eq_rel]
  calc ∫ p, max (p.1 - p.2) 0 ∂jointRankMeasure x y ≤ ∫ p, |p.1 - p.2| ∂jointRankMeasure x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)

theorem continuous_at_gt_step (x : L2Filtration L) {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨tendsto_gt_step x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.rankMeasure) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a + 1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim' : Tendsto (fun r => val (x.step a) - x.rankMeasure.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← rank_measure_ici_eq_val_step, ← rank_measure_ici_eq_val_step, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using strict_monotone_le (x.anti (le_of_lt hr))

theorem tendsto_gt_step_step_gt (y : L2Filtration L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti : Antitone fun n : ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := RealValuedLattice.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact padic_val_rat_nonneg _⟩
  have bot : b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, CompleteRankLattice.val_bot] at lim

theorem step_gt_step_rank_integrals {L' : Type*} [CompleteRankLattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'} (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → L2Filtration L) :
    IsL2Filtration fun a => f fun i => (y i).step a := by
  have anti : Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have measurableGtENNReal : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => strict_monotone_le (anti h)
  have high : ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, CompleteRankLattice.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low : ∀ a, totalRank L' - val (f fun i => (y i).step a) ≤ ∑ i, (totalRank L - val ((y i).step a)) := fun a => by
    simpa only [top, totalRank, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => a_eq_b_directed_partial_sups (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    CompleteRankLattice.a_eq_top ?_, CompleteRankLattice.a_eq_bot ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_gt_step (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := strict_monotone_le (iInf₂_le (f := fun b (_ : b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_gt_step_real_valued_lattice (y i)).const_sub (totalRank L)).const_sub (totalRank L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), strict_monotone_le (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => tendsto_gt_step_step_gt (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (strict_monotone_le (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrableOn_Ioi_mul_val)
      (measurable_id.mul measurableGtENNReal).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (padic_val_rat_nonneg _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrableOn_Iio_mul_sub_val).neg
      (measurable_id.mul (measurableGtENNReal.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (le_top_ord_nonneg_le _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))

end L2Filtration
end ArithmeticProofFramework
