-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
import ArithmeticFoundation.MetricUltralimits.CAT0Ultralimits.PIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

private theorem dist_identity_metric_space_dist {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] (p q : PiLp 2 X) :
    dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (by positivity)

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, IsCompleteCAT0 (X i)] :
    IsCompleteCAT0 (PiLp 2 X) where
  exists_mid_dist_sq_le p q := by
    choose m hm using fun i => IsCompleteCAT0.exists_mid_dist_sq_le (p.ofLp i) (q.ofLp i)
    refine ⟨WithLp.toLp 2 m, fun z => ?_⟩
    simp only [dist_identity_metric_space_dist, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hm i (z.ofLp i)
def MetricSpaceDist (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (MetricSpaceDist c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := by rw [dist_self (α := X), mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le
  eq_of_dist_eq_zero h := eq_of_dist_eq_zero (γ := X) ((mul_eq_zero.1 h).resolve_left c.2.ne')
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [IsCompleteCAT0 X] : IsCompleteCAT0 (MetricSpaceDist c X) := by
  have hd : ∀ x y : X, dist (α := MetricSpaceDist c X) x y = c.1 * dist x y := fun _ _ => rfl
  let e : X → MetricSpaceDist c X := id
  have hlip : LipschitzWith ⟨c.1, c.2.le⟩ e := LipschitzWith.of_dist_le_mul fun x y => (hd x y).le
  have hanti : AntilipschitzWith ⟨c.1⁻¹, inv_nonneg.2 c.2.le⟩ e :=
    AntilipschitzWith.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge
  have : CompleteSpace (MetricSpaceDist c X) :=
    ((hanti.isUniformInducing hlip.uniformContinuous).completeSpace_congr Function.surjective_id).1 inferInstance
  refine ⟨fun x y => ?_⟩
  obtain ⟨m, hm⟩ := IsCompleteCAT0.exists_mid_dist_sq_le (X := X) x y
  refine ⟨m, fun (z : X) => ?_⟩
  change (c.1 * dist (α := X) z m) ^ 2 ≤ ((c.1 * dist (α := X) z x) ^ 2 + (c.1 * dist (α := X) z y) ^ 2) / 2 -
    (c.1 * dist (α := X) x y) ^ 2 / 4
  nlinarith [mul_le_mul_of_nonneg_left (hm z) (sq_nonneg c.1)]
namespace IsCompleteCAT0
theorem of_lp_identity {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, IsCompleteCAT0 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (geodesicPoint x y t).ofLp i = geodesicPoint (x.ofLp i) (y.ofLp i) t := by
  rw [← SurjectiveMkSeparationQuotientTheory.p_identity_cat0_ultralimits (p := WithLp.toLp 2 fun i => geodesicPoint (x.ofLp i) (y.ofLp i) t) ht fun z => ?_]
  simp only [dist_identity_metric_space_dist, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => dist_sq_geodesic_point_le (x.ofLp i) (y.ofLp i) (z.ofLp i) ht
theorem p_identity_dist (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : geodesicPoint (X := MetricSpaceDist c X) x y t = geodesicPoint (X := X) x y t := by
  refine (SurjectiveMkSeparationQuotientTheory.p_identity_cat0_ultralimits (X := MetricSpaceDist c X) ht fun (z : X) => ?_).symm
  change (c.1 * dist z (geodesicPoint x y t)) ^ 2 ≤
    (1 - t) * (c.1 * dist z x) ^ 2 + t * (c.1 * dist z y) ^ 2 - t * (1 - t) * (c.1 * dist x y) ^ 2
  nlinarith [mul_le_mul_of_nonneg_left (dist_sq_geodesic_point_le (X := X) x y z ht) (sq_nonneg c.1)]
end IsCompleteCAT0

end ArithmeticProofFramework
