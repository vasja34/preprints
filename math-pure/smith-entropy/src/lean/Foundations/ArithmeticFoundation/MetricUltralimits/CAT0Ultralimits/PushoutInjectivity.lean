-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.CAT0Ultralimits.SeparationQuotientMetricSpace
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.UnivEqProj
import ArithmeticFoundation.MetricUltralimits.CAT0Ultralimits.ToCompleteSpaceCompleteSpace

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, IsCompleteCAT0 (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : IsCompleteCAT0 (SeparationQuotientUltrafilter 𝒰 X o s) := SurjectiveMkSeparationQuotientTheory.to_complete_space_complete_space
namespace SeparationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem injective_eq_is_pushout (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : SeparationQuotientUltrafilter 𝒰 X o s → SeparationQuotientUltrafilter 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) → F (mk x) = mk y := by
  obtain ⟨F, hF, -, hmkImpl⟩ := SurjectiveMkSeparationQuotientTheory.lipschitz_with_identity (s := s) (s' := s) f K (.of_forall fun i a b => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)) ho
  exact ⟨F, hF, fun x y hy => hmkImpl x y (.of_forall hy)⟩
theorem p_identity_surjective_eq [∀ i, IsCompleteCAT0 (X i)] (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = IsCompleteCAT0.geodesicPoint (x.val i) (y.val i) t) : IsCompleteCAT0.geodesicPoint (mk x) (mk y) t = mk z :=
  (SurjectiveMkSeparationQuotientTheory.p_identity_cat0_ultralimits ht (SurjectiveMkSeparationQuotientTheory.dist_bound_to_complete_space_complete_space x y z ht h)).symm
theorem surjective_in_proof_pushout_injectivity : Function.Surjective (mk : UltrafilterMetricSpaceBddData 𝒰 X o s → SeparationQuotientUltrafilter 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendsto_gt_dist (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := SurjectiveMkSeparationQuotientTheory.tendsto_gt_dist x y
theorem mk_eq_mk_impl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := SurjectiveMkSeparationQuotientTheory.mk_eq_mk_impl
theorem mk_congr_impl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  SurjectiveMkSeparationQuotientTheory.mk_congr_impl h
theorem lipschitz_with_identity {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : SeparationQuotientUltrafilter 𝒰 X o s → SeparationQuotientUltrafilter 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s, ∃ y : UltrafilterMetricSpaceBddData 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := SurjectiveMkSeparationQuotientTheory.lipschitz_with_identity f K hf ho
theorem dist_bound_is_closed_convex_nonempty [∀ i, IsCompleteCAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = IsCompleteCAT0.geodesicPoint (x.val i) (y.val i) t := SurjectiveMkSeparationQuotientTheory.dist_bound_is_closed_convex_nonempty x y ht
end SeparationQuotientUltrafilter

end ArithmeticProofFramework
