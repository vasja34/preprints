-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction IsCompleteCAT0
variable {L : Type*} [CompleteRankLattice L] (hm : totalRank L = 1)
include hm

theorem value_eq_zero_mid_le_dist (x : L2Filtration L) : x.shiftByNegFirstMoment.firstMoment = 0 := by rw [shiftByNegFirstMoment, nat_abs_eq_add, hm]; ring

theorem nat_abs_identity_mid_le_dist (x : L2Filtration L) (c : ℝ) : (x.shift c).shiftByNegFirstMoment = x.shiftByNegFirstMoment := by
  rw [shiftByNegFirstMoment, shiftByNegFirstMoment, nat_abs_identity, nat_abs_eq_add, hm]; congr 1; ring

theorem mid_eq (x : L2Filtration L) : x.shiftByNegFirstMoment.shiftByNegFirstMoment = x.shiftByNegFirstMoment := nat_abs_identity_mid_le_dist hm x _

theorem const_eq_zero_mid_le_dist (c : ℝ) : (const c : L2Filtration L).shiftByNegFirstMoment = 0 := by
  rw [← nat_abs_eq_const, nat_abs_identity_mid_le_dist hm, shiftByNegFirstMoment, value_eq_zero_matrix_identity, neg_zero, nat_abs_eq_x]

theorem matrix_identity_mid_le_dist (x y : L2Filtration L) : conePairing x.shiftByNegFirstMoment y.shiftByNegFirstMoment = conePairing x y - x.firstMoment * y.firstMoment := by
  rw [show y.shiftByNegFirstMoment = y.shift (-y.firstMoment) from rfl, matrix_identity_bounded_step_filtrations, value_eq_zero_mid_le_dist hm, shiftByNegFirstMoment, matrix_identity_real]; ring

theorem pow_identity_mid_le_dist (x : L2Filtration L) : radius x.shiftByNegFirstMoment ^ 2 = radius x ^ 2 - x.firstMoment ^ 2 := by
  rw [← matrix_eq_pow, ← matrix_eq_pow, matrix_identity_mid_le_dist hm, sq]

theorem dist_identity_mid_le_dist (x y : L2Filtration L) : dist x y ^ 2 = dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ^ 2 + (x.firstMoment - y.firstMoment) ^ 2 := by
  rw [integrable_on_eq_ioi, integrable_on_eq_ioi, pow_identity_mid_le_dist hm, pow_identity_mid_le_dist hm, matrix_identity_mid_le_dist hm]; ring

theorem dist_bound_mid_le_dist (x y : L2Filtration L) : dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_identity_mid_le_dist hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem dist_bound_bounded_step_filtrations (x : L2Filtration L) (c : ℝ) : radius x.shiftByNegFirstMoment ≤ dist x (const c) := by
  have := dist_bound_mid_le_dist hm x (const c)
  rwa [const_eq_zero_mid_le_dist hm] at this

theorem r_bound_mid_le_dist (x : L2Filtration L) : radius x.shiftByNegFirstMoment ≤ radius x := dist_bound_bounded_step_filtrations hm x 0

theorem dist_eq_pow_mid_le_dist (x : L2Filtration L) (c : ℝ) : dist x (const c) ^ 2 = radius x.shiftByNegFirstMoment ^ 2 + (x.firstMoment - c) ^ 2 := by
  rw [dist_identity_mid_le_dist hm, const_eq_zero_mid_le_dist hm, card_eq_c, hm, mul_one, radius]

theorem mid_le_dist (x y : L2Filtration L) :
    radius (mid x y).shiftByNegFirstMoment ^ 2 ≤ (radius x.shiftByNegFirstMoment ^ 2 + radius y.shiftByNegFirstMoment ^ 2) / 2 - dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ^ 2 / 4 := by
  have cn := dist_sq_geodesic_point_le x y (const ((x.firstMoment + y.firstMoment) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_eq_pow_mid_le_dist hm, dist_eq_pow_mid_le_dist hm, dist_eq_pow_mid_le_dist hm,
    dist_identity_mid_le_dist hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((geodesicPoint x y (1 / 2)).firstMoment - (x.firstMoment + y.firstMoment) / 2)]

end L2Filtration
end ArithmeticProofFramework
