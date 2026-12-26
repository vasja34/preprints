-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.CAT0Ultralimits.PushoutInjectivity
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.DistanceUnderScaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SeparationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RadialMetricAction (X i)] {s : I → ℝ}
theorem filter_le_c_separation_quotient_zero_smul (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := RadialMetricAction.valuation_identity_distance_under_scaling a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def distTendstoNhdsUnique (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, filter_le_c_separation_quotient_zero_smul a x⟩
private theorem dist_identity_ultraproducts_and_idempotents (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    dist (mk (distTendstoNhdsUnique a x)) (mk (distTendstoNhdsUnique a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendsto_gt_dist _ _) (((tendsto_gt_dist x y).const_mul (a : ℝ)).congr fun i => by
    simp only [distTendstoNhdsUnique, RadialMetricAction.dist_identity]; ring)
theorem separation_quotient_mk_eq_mk_eq (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (distTendstoNhdsUnique a x) = mk (distTendstoNhdsUnique a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [dist_identity_ultraproducts_and_idempotents, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s → SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (distTendstoNhdsUnique a x)) (separation_quotient_mk_eq_mk_eq a)
def aevalIff : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem smul_eq_x (x : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := surjective_in_proof_pushout_injectivity x
  exact mk_congr_impl (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem smul_identity_separation_quotient_zero_smul (a b : ℝ≥0) (x : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := surjective_in_proof_pushout_injectivity x
  exact mk_congr_impl (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 0 x = aevalIff := by
  obtain ⟨x, rfl⟩ := surjective_in_proof_pushout_injectivity x
  exact mk_congr_impl (.of_forall fun i => RadialMetricAction.value_eq_zero_radial_metric_action (x.val i))
theorem dist_identity_separation_quotient_zero_smul (a : ℝ≥0) (x y : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := surjective_in_proof_pushout_injectivity x
  obtain ⟨y, rfl⟩ := surjective_in_proof_pushout_injectivity y
  exact dist_identity_ultraproducts_and_idempotents a x y
theorem dist_identity_separation_quotient_ultrafilter (a b : ℝ≥0) (x : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x aevalIff := by
  obtain ⟨x, rfl⟩ := surjective_in_proof_pushout_injectivity x
  exact tendsto_nhds_unique (tendsto_gt_dist (distTendstoNhdsUnique a x) (distTendstoNhdsUnique b x))
    (((tendsto_gt_dist x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [distTendstoNhdsUnique, RadialMetricAction.dist_smul_smul_eq_abs_sub]; ring)
end SeparationQuotientUltrafilter
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, RadialMetricAction (X i)]
    (s : I → ℝ) : RadialMetricAction (SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s) where
  zero := SeparationQuotientUltrafilter.aevalIff
  smul := SeparationQuotientUltrafilter.smul
  one_smul := SeparationQuotientUltrafilter.smul_eq_x
  mul_smul := SeparationQuotientUltrafilter.smul_identity_separation_quotient_zero_smul
  zero_smul' := SeparationQuotientUltrafilter.zero_smul'
  dist_smul_eq_mul := SeparationQuotientUltrafilter.dist_identity_separation_quotient_zero_smul
  dist_smul_smul_eq_abs_sub := SeparationQuotientUltrafilter.dist_identity_separation_quotient_ultrafilter
namespace SeparationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RadialMetricAction (X i)] {s : I → ℝ}
open RadialMetricAction
theorem subfield_identity_eq (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : a • mk x = mk (distTendstoNhdsUnique a x) := rfl
theorem const_identity_top_comap_bound_const_data : (0 : SeparationQuotientUltrafilter 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_gt_lam (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * radius (x.val i)) 𝒰 (𝓝 (radius (mk x))) := tendsto_gt_dist x ⟨fun _ => 0, 0, by simp⟩
theorem tendsto_gt_lim (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * conePairing (x.val i) (y.val i)) 𝒰 (𝓝 (conePairing (mk x) (mk y))) := by
  refine (((((tendsto_gt_lam x).pow 2).add ((tendsto_gt_lam y).pow 2)).sub ((tendsto_gt_dist x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [conePairing, mul_pow, sq_abs]
  ring
theorem exists_dist_bound_box [∀ i, IsCompleteCAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := dist_bound_is_closed_convex_nonempty x y (t := 1 / 2) (by norm_num)
  refine ⟨distTendstoNhdsUnique 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, IsCompleteCAT0.mid, p_identity_surjective_eq x y m (by norm_num) hm, subfield_identity_eq]
end SeparationQuotientUltrafilter

end ArithmeticProofFramework
