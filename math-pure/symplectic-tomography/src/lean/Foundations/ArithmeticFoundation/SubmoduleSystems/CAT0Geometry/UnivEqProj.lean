-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.DistProj
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.CompactProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem proj_le_dist {K : Set X} (h : IsClosedConvexNonempty K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (t_eq_polynomial K x).choose_spec h
theorem proj_membership {K : Set X} (h : IsClosedConvexNonempty K) (x : X) : proj K x ∈ K := (proj_le_dist h x).1
theorem dist_bound_dist [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (z : X) : dist z (distBoundInter s w x) ^ 2 + ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 := (dist_bound_choose s w x).choose_spec h0 h1 z
theorem dist_bound_univ_eq_proj {K : Set X} (h : IsClosedConvexNonempty K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y :=
  MetricSpaceConvexTheory.dist_bound_univ_eq_proj h x hy
theorem p_eq_proj {K : Set X} (h : IsClosedConvexNonempty K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x :=
  MetricSpaceConvexTheory.p_eq_proj h hp hd
theorem proj_eq_x {K : Set X} (h : IsClosedConvexNonempty K) {x : X} (hx : x ∈ K) : proj K x = x :=
  MetricSpaceConvexTheory.proj_eq_x h hx
theorem proj_identity_univ_eq_proj {K K' : Set X} (h : IsClosedConvexNonempty K) (h' : IsClosedConvexNonempty K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  MetricSpaceConvexTheory.proj_identity_univ_eq_proj h h' hs hx
theorem proj_identity_cat0_geometry {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : IsClosedConvexNonempty K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  MetricSpaceConvexTheory.proj_identity_cat0_geometry hf h x
theorem lipschitz_with_proj {K : Set X} (h : IsClosedConvexNonempty K) : LipschitzWith 1 (proj K) :=
  MetricSpaceConvexTheory.lipschitz_with_proj h
theorem dist_le_r {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetricSpaceConvexTheory.dist_le_r x r h
theorem mul_action_fixed_points {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : IsClosedConvexNonempty (MulAction.fixedPoints G X) :=
  MetricSpaceConvexTheory.mul_action_fixed_points h
theorem tendsto_gt_proj {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvexNonempty (K n))
    (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  MetricSpaceConvexTheory.tendsto_gt_proj h hK ne x
theorem closure_gt_proj {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvexNonempty (K n))
    (hK : Monotone K) (x : X) : IsClosedConvexNonempty (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨MetricSpaceConvexTheory.closure_in_proof h hK, MetricSpaceConvexTheory.closure_gt_proj h hK x⟩
theorem dist_le_r_univ_eq_proj {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X} (hK : IsClosedConvexNonempty K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetricSpaceConvexTheory.dist_le_r_univ_eq_proj hK x r hx h
section distSumEquivBIdentityGt
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem k_membership_sum_equiv_b_identity_gt {K : Set X} (hK : IsClosedConvexNonempty K) (hx : ∀ i ∈ s, x i ∈ K) : distBoundInter s w x ∈ K :=
  MetricSpaceConvexTheory.k_membership_sum_equiv_b_identity_gt s w x h0 h1 hK hx
theorem k_membership_range_gt {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (distBoundInter s w x) = distBoundInter s w fun i => f (x i) :=
  MetricSpaceConvexTheory.k_membership_range_gt s w x h0 h1 hf
theorem dist_bound_dist_bound_inter (y : ι → X) : dist (distBoundInter s w x) (distBoundInter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  MetricSpaceConvexTheory.dist_bound_dist_bound_inter s w x h0 h1 y
theorem sum_equiv_b_identity_gt {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    distBoundInter t (fun k => w (e k)) (fun k => x (e k)) = distBoundInter s w x :=
  MetricSpaceConvexTheory.sum_equiv_b_identity_gt s w x h0 h1 t e he
end distSumEquivBIdentityGt
theorem univ_eq_proj [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) :
    distBoundInter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  MetricSpaceConvexTheory.univ_eq_proj y
end IsCompleteCAT0

end ArithmeticProofFramework
