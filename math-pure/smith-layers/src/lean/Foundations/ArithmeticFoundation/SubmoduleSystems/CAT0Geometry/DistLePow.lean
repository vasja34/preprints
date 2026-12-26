-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.UnivEqProj
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.NotFalseNotTrue
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.FixedPoints
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.LeOfTendstoOfTendstoConstMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

private theorem dist_bound_private {K : Set X} (h : IsClosedConvexNonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := dist_bound_tensor_valuation u (proj K u) (proj K y) y
  have angle := (proj_le_dist h y).2 _ (proj_membership h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem dist_bound_cat0_geometry (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := dist_le_dist_update x
theorem dist_bound_group {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (distLimUnder (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := dist_bound_fixed_points_cat0_geometry y n
theorem dist_bound_coordinate_partition {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : CommuteMvPolynomialCondition K) (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.proj_membership S T _ (proj_membership (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (dist_bound_univ_eq_proj (h.cc _) y mem) 2).trans (dist_bound_private (h.cc S) y _)
theorem dist_proj {γ : ℝ≥0 → X} {c : ℝ} (h : DistLimUnderCondition γ c) : IsGeodesicallyConcave (limUnderAtTop γ) := h.le_of_tendsto_of_tendsto_const_mul_cat0_geometry
theorem dist_bound_dist_le_pow {K : Set X} (h : IsClosedConvexNonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := dist_bound_private h u y
theorem dist_le_r_dist_le_pow {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (distLimUnder x n) (distLimUnder y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := add_mem_icc_fixed_points n
    have toLexIdentity := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (dist_geodesic_point_le _ _ _ _ hα).trans ?_
    linarith
theorem k_membership_dist_le_pow {K : Set X} (hK : IsGeodesicallyConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    distLimUnder x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (add_mem_icc_fixed_points n)
theorem succ_dist_gt {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (distLimUnder x n) = distLimUnder (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add_identity_fixed_points, add_identity_fixed_points, lipschitz_dist_eq_eq hf _ _ (add_mem_icc_fixed_points n), ih]
theorem dist_le_pow_cat0_geometry {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (distLimUnder x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (distLimUnder x i) (x (i + 1)) ^ 2) :
    dist (distLimUnder x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [distLimUnder] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine add_bound_fixed_points n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (dist_bound_fixed_points (add_mem_icc_fixed_points n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end IsCompleteCAT0

end ArithmeticProofFramework
