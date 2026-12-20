-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.CAT0Ultralimits.CompleteSpace
public import ArithmeticFoundation.MetricUltralimits.CAT0Ultralimits.PIdentity
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.UnivEqProj

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.SurjectiveMkSeparationQuotientTheory
open SeparationQuotientUltrafilter IsCompleteCAT0
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, IsCompleteCAT0 (X i)]

omit [∀ i, IsCompleteCAT0 (X i)] in
theorem tendsto_gt_dist_to_complete_space_complete_space (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendsto_gt_dist x y).pow 2

theorem dist_bound_is_closed_convex_nonempty (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = geodesicPoint (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => geodesicPoint (x.val i) (y.val i) t,
    filter_le_c x ((dist_bound_mk_congr x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, dist_identity_priority_normed_add_comm_group _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem dist_bound_to_complete_space_complete_space (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = geodesicPoint (x.val i) (y.val i) t) (p : SeparationQuotientUltrafilter 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_gt_dist_to_complete_space_complete_space w z) ((((tendsto_gt_dist_to_complete_space_complete_space w x).const_mul (1 - t)).add
    ((tendsto_gt_dist_to_complete_space_complete_space w y).const_mul t)).sub ((tendsto_gt_dist_to_complete_space_complete_space x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (dist_sq_geodesic_point_le (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem to_complete_space_complete_space : IsCompleteCAT0 (SeparationQuotientUltrafilter 𝒰 X o s) where
  toCompleteSpace := complete_space_in_proof
  exists_mid_dist_sq_le p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := dist_bound_is_closed_convex_nonempty x y ht
    exact ⟨mk z, fun w => (dist_bound_to_complete_space_complete_space x y z ht hz w).trans_eq (by ring)⟩

end ArithmeticProofFramework.SurjectiveMkSeparationQuotientTheory
