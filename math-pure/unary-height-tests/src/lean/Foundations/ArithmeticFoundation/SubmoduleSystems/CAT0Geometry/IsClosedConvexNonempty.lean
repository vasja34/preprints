-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IsCompleteCAT0
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.LeOfSqLeSqInterLeft

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem dist_bound_is_closed_convex_nonempty (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  MetricSpaceMidTheory.dist_bound_metric_space_mid_theory x y t
def geodesicPoint (x y : X) (t : ℝ) : X := (dist_bound_is_closed_convex_nonempty x y t).choose
def mid (x y : X) : X := geodesicPoint x y (1 / 2)
theorem dist_sq_geodesic_point_le (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (geodesicPoint x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (dist_bound_is_closed_convex_nonempty x y t).choose_spec ht z
def IsGeodesicallyConvex (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, geodesicPoint x y t ∈ K
def IsGeodesicallyConcave (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (geodesicPoint x y t)
structure IsClosedConvexNonempty (K : Set X) : Prop where
  closed : IsClosed K
  convex : IsGeodesicallyConvex K
  ne : K.Nonempty
def distLimUnder (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => geodesicPoint (distLimUnder x n) (x (n + 1)) (1 / (n + 2))
def DistLimUnderCondition (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def limUnderAtTop (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end IsCompleteCAT0

end ArithmeticProofFramework
