-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IsClosedConvexNonempty
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.LeftMemIccDistComm
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.MidpointEuclideanGeometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem dist_geodesic_point_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicPoint x y t) (geodesicPoint x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  MetricSpaceMidTheory.dist_bound_linarith x y x' y' ht
theorem dist_bound_mul_mem_of_real (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  MetricSpaceMidTheory.dist_bound_mul_mem_of_real x x' y y'
theorem icc_dist_eq {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geodesicPoint x y t) = geodesicPoint (f x) (f y) t :=
  MetricSpaceMidTheory.icc_dist_eq hf h ht
theorem dist_identity_priority_normed_add_comm_group (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist x (geodesicPoint x y t) = t * dist x y :=
  MetricSpaceMidTheory.dist_identity_priority_normed_add_comm_group x y ht
theorem dist_identity_metric_space_mid_theory (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodesicPoint x y t) y = (1 - t) * dist x y :=
  MetricSpaceMidTheory.dist_identity_metric_space_mid_theory x y ht
theorem p_identity {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodesicPoint x y t :=
  MetricSpaceMidTheory.p_identity ht h₁ h₂
theorem mid_identity_priority_normed_add_comm_group (x y : X) : mid x y = mid y x :=
  MetricSpaceMidTheory.mid_identity_priority_normed_add_comm_group x y
theorem dist_bound_priority_normed_add_comm_group (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  MetricSpaceMidTheory.dist_bound_priority_normed_add_comm_group x y z
theorem tendsto_gt_priority_normed_add_comm_group {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geodesicPoint (x i) (y i) (t i)) l (𝓝 (geodesicPoint a b τ)) :=
  MetricSpaceMidTheory.tendsto_gt_priority_normed_add_comm_group hx hy ht h hτ
theorem dist_bound_tensor_valuation (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  MetricSpaceMidTheory.dist_bound_tensor_valuation a b c d
theorem dist_identity_geodesic_point {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (geodesicPoint x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (geodesicPoint z x s) (geodesicPoint z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  MetricSpaceMidTheory.dist_identity_geodesic_point hτ h hs ht
theorem lipschitz_dist_eq_eq {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : Isometry f) (x y : X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geodesicPoint x y t) = geodesicPoint (f x) (f y) t :=
  icc_dist_eq hf.lipschitz (hf.dist_eq x y) ht
theorem isometry_smul_closure_eq {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • geodesicPoint x y t = geodesicPoint (g • x) (g • y) t := lipschitz_dist_eq_eq (isometry_smul X g) x y ht
theorem IsGeodesicallyConvex.exists_char_zero_is_alg_closed_priority_normed_add_comm_group {K : Set X} (h : IsGeodesicallyConvex K) : IsGeodesicallyConvex (closure K) :=
  MetricSpaceMidTheory.closure_in_proof_midpoint_euclidean_geometry h
theorem IsGeodesicallyConvex.mem_i_inter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsGeodesicallyConvex (K i)) : IsGeodesicallyConvex (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem IsGeodesicallyConvex.aeval_identity_cat0_geometry {K K' : Set X} (h : IsGeodesicallyConvex K) (h' : IsGeodesicallyConvex K') : IsGeodesicallyConvex (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem IsClosedConvexNonempty.aeval_identity_priority_normed_add_comm_group [Nonempty X] : IsClosedConvexNonempty (Set.univ : Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩
theorem IsClosedConvexNonempty.aeval_identity_cat0_geometry {K K' : Set X} (h : IsClosedConvexNonempty K) (h' : IsClosedConvexNonempty K') (ne : (K ∩ K').Nonempty) : IsClosedConvexNonempty (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.aeval_identity_cat0_geometry h'.convex, ne⟩
theorem IsClosedConvexNonempty.mem_i_inter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsClosedConvexNonempty (K i)) (ne : (⋂ i, K i).Nonempty) :
    IsClosedConvexNonempty (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .mem_i_inter fun i => (h i).convex, ne⟩
theorem mem_set_of_eq_metric_space_eq {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : IsGeodesicallyConvex {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [lipschitz_dist_eq_eq hf x y ht, lipschitz_dist_eq_eq hg x y ht, hx, hy]
theorem range_in_proof_priority_normed_add_comm_group {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    IsClosedConvexNonempty (Set.range f) :=
  MetricSpaceMidTheory.range_in_proof_priority_normed_add_comm_group hf
theorem IsClosedConvexNonempty.icc_have_i {K : Set X} (h : IsClosedConvexNonempty K) : IsCompleteCAT0 K :=
  MetricSpaceMidTheory.to_complete_space_closed h
theorem IsClosedConvexNonempty.have_i_in_proof {K : Set X} (h : IsClosedConvexNonempty K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.icc_have_i; geodesicPoint x y t : K) : X) = geodesicPoint (x : X) y t :=
  haveI := h.icc_have_i; lipschitz_dist_eq_eq isometry_subtype_coe x y ht
omit [IsCompleteCAT0 X] in
theorem priority_normed_add_comm_group [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : IsCompleteCAT0 X :=
  MetricSpaceMidTheory.priority_normed_add_comm_group hD h
instance (priority := 100) midpoint_euclidean_geometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : IsCompleteCAT0 E :=
  MetricSpaceMidTheory.midpoint_euclidean_geometry
end IsCompleteCAT0

end ArithmeticProofFramework
