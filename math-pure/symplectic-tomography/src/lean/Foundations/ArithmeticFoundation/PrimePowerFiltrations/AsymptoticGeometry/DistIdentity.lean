-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace RadialMetricAction
variable {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
open IsCompleteCAT0

theorem matrix_identity_dist_identity (z x y : X) : conePairing z (mid x y) = conePairing z (x ⊞₂ y) / 2 := by
  rw [mid_identity, matrix_identity_cat0_geometry]; push_cast; ring

theorem mid_eq_dist (x y : X) : radius (mid x y) ^ 2 = (radius x ^ 2 + radius y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [mid_identity, valuation_identity_distance_under_scaling, mul_pow, pow_eq_matrix, integrable_on_eq_ioi]; push_cast; ring

theorem dist_identity_asymptotic_geometry {z x y : X} (e : conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (geodesicPoint x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, integrable_on_eq_ioi z, matrix_identity_dist_identity, mid_eq_dist, e, integrable_on_eq_ioi z x, integrable_on_eq_ioi z y]; ring
  have flat := dist_identity_geodesic_point (by norm_num) cn mulMemOfReal mulMemOfReal
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [box_mid_identity_eq x, box_mid_identity_eq y, box, box, dist_identity, mul_pow, mid, mid, flat]
  push_cast; ring

end RadialMetricAction

end ArithmeticProofFramework
