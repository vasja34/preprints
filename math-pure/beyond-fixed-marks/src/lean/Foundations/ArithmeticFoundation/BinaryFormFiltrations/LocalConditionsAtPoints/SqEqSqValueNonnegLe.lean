-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity
public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem step_bound_in_proof_sq_eq_sq_value_nonneg_le (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [step_eq_icc]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem x_eq_y_sq_eq_sq_value_nonneg_le {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  ext a
  exact RealValuedLattice.a_eq_b_directed_partial_sups (h a) (by rw [← rank_measure_ici_eq_val_step, ← rank_measure_ici_eq_val_step, integral_eq_iff_of_ae_le_integrable_gt_eq h hm])

theorem z_identity_sq_eq_sq_value_nonneg_le {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : x ⊞₂ y = z :=
  x_eq_y_sq_eq_sq_value_nonneg_le (step_bound_in_proof_add_identity h) (by rwa [add_identity])

theorem z_identity_add_identity_eq {x y z : L2Filtration L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine z_identity_sq_eq_sq_value_nonneg_le (fun s t => ?_) (by simp only [add_identity, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [step_eq_icc]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, CompleteRankLattice.inf_le_inf_left_rel_bound_eq (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := step_bound_in_proof_sq_eq_sq_value_nonneg_le y z (c - t - a) t
  have h₃ := step_bound_in_proof_sq_eq_sq_value_nonneg_le x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendsto_gt_step_sq_eq_sq_value_nonneg_le (y : L2Filtration L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := CompleteRankLattice.tendsto_gt_at_top_measured_systems y.anti
  rwa [y.bot, CompleteRankLattice.val_bot] at this

theorem antitone_anti_sq_eq_sq_value_nonneg_le {L' J : Type*} [CompleteRankLattice L'] [Fintype J] (y : J → L2Filtration L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, totalRank L - val (s a) ≤ ∑ j, (totalRank L' - val ((y j).step a))) : IsL2Filtration s := by
  have hvImpl : Antitone fun a => val (s a) := fun a b h => strict_monotone_le (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine RealValuedLattice.a_eq_b_directed_partial_sups (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_gt_step (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := strict_monotone_le (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine CompleteRankLattice.a_eq_top ?_
    have lim : Tendsto (fun n : ℕ => totalRank L - ∑ j, (totalRank L' - val ((y j).step (-n)))) atTop (𝓝 (totalRank L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_gt_step_real_valued_lattice (y j)).const_sub (totalRank L')).const_sub (totalRank L)
    refine le_of_tendsto' lim fun n => ?_
    have := strict_monotone_le (le_iSup s (-n))
    linarith [lo (-n)]
  · refine CompleteRankLattice.a_eq_bot ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_gt_step_sq_eq_sq_value_nonneg_le (y j)
    exact ge_of_tendsto' lim fun a => (strict_monotone_le (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Ioi_mul_val)
      (measurable_id.mul hvImpl.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (padic_val_rat_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Iio_mul_sub_val).neg
      (measurable_id.mul (measurable_const.sub hvImpl.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (le_top_ord_nonneg_le _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem step_identity_sq_eq_sq_value_nonneg_le (x : L2Filtration L) : x.firstMoment = ∫ a, (val (x.step a) - if a ≤ 0 then totalRank L else 0) := by
  simpa [top_eq_const, matrix_eq_mul, totalRank] using step_identity_deg_identity_top_identity_gt ⊤ x

theorem sq_eq_sq_value_nonneg_le (hm : totalRank L = 1) (x : L2Filtration L) : |x.firstMoment| ≤ radius x := by
  have h := matrix_le_mul (ofLatticeElement (⊤ : L)) x
  have h₁ : radius (ofLatticeElement (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (value_nonneg _) zero_le_one).1 (by rw [pow_identity_matrix_identity, one_pow]; exact hm)
  rwa [h₁, top_eq_const, matrix_eq_mul, one_mul, one_mul] at h

end L2Filtration
end ArithmeticProofFramework
