-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [IsCompleteCAT0 X]

theorem dist_bound_drop_gt (γ : ℝ≥0 → X) (s : ℝ≥0) : IsGeodesicallyConcave fun n => distHstTendstoCoeAtTop γ n s := by
  intro x y t ht
  have cn := dist_sq_geodesic_point_le x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [distHstTendstoCoeAtTop, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem DistLimUnderCondition.le_of_tendsto_of_tendsto_const_mul_cat0_geometry (h : DistLimUnderCondition γ c) : IsGeodesicallyConcave (limUnderAtTop γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_dist x).const_mul _).add ((h.tendsto_dist y).const_mul _))
    (h.tendsto_dist _) fun s => dist_bound_drop_gt γ s x y t ht

end IsCompleteCAT0
end ArithmeticProofFramework
