-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import ArithmeticFoundation.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem null_ici_le {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointRankMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      measure_eq_step_mem_lp_gt_measure, joint_rank_measure_ici_prod_ici, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem integral_eq_iff_of_ae_le_integrable_gt_eq {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x.rankMeasure = y.rankMeasure := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointRankMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y) (null_ici_le h)]
    refine le_antisymm (integral_mono_ae (integrable_gt_prod_identity x y) (integrable_gt_measure_matrix_identity x y) (null_ici_le h)) ?_
    rwa [← measure_identity_first_moment, ← measure_identity_model]
  rw [← map_fst_joint_rank_measure x y, ← map_snd_joint_rank_measure x y]
  exact Measure.map_congr eq

theorem step_bound_in_proof_add_identity {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [step_eq_icc, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem add_identity_embeddings_and_limits {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : z.rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [← measure_identity_is_closed_membership, integral_eq_iff_of_ae_le_integrable_gt_eq (step_bound_in_proof_add_identity h) (by rwa [add_identity])]

end L2Filtration
end ArithmeticProofFramework
