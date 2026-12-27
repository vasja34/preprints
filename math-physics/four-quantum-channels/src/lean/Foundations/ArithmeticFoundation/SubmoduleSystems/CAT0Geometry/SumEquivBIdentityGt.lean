-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.ClosureGtProj
import ArithmeticFoundation.MetricUltralimits.CAT0Ultralimits.MetricSpaceDist

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceConvexTheory
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

section distSumEquivBIdentityGt
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem dist_bound_dist (z : X) : dist z (distBoundInter s w x) ^ 2 + ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (dist_bound_choose s w x).choose_spec h0 h1 z

theorem dist_bound_sum_equiv_b_identity_gt (z : X) : ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (dist_bound_dist s w x h0 h1 z)

theorem b_identity_sum_equiv_b_identity_gt {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2) : b = distBoundInter s w x :=
  x_eq_y_closure_gt_proj (by linarith [dist_bound_dist s w x h0 h1 b])

theorem k_membership_sum_equiv_b_identity_gt {K : Set X} (hK : IsClosedConvexNonempty K) (hx : ∀ i ∈ s, x i ∈ K) : distBoundInter s w x ∈ K := by
  have h : proj K (distBoundInter s w x) = distBoundInter s w x := by
    refine b_identity_sum_equiv_b_identity_gt s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((proj_le_dist hK (distBoundInter s w x)).2 _ (hx i hi))
  rw [← h]
  exact proj_membership hK _

theorem k_membership_range_gt {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (distBoundInter s w x) = distBoundInter s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := k_membership_sum_equiv_b_identity_gt s w (fun i => f (x i)) h0 h1 (range_in_proof_priority_normed_add_comm_group hf) fun i _ => ⟨x i, rfl⟩
  refine b_identity_sum_equiv_b_identity_gt s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact dist_bound_sum_equiv_b_identity_gt s w x h0 h1 b

theorem dist_bound_dist_bound_inter (y : ι → X) : dist (distBoundInter s w x) (distBoundInter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := distBoundInter s w x with hb
  set c := distBoundInter s w y with hc
  refine d_le_r (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := dist_bound_dist s w x h0 h1 c
  have h₂ := dist_bound_dist s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (dist_bound_mul_mem_of_real b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem sum_equiv_b_identity_gt {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    distBoundInter t (fun k => w (e k)) (fun k => x (e k)) = distBoundInter s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine b_identity_sum_equiv_b_identity_gt s w x h0 h1 ?_
  have h := dist_bound_sum_equiv_b_identity_gt t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (distBoundInter s w x)
  rwa [hsum fun i => w i * dist (distBoundInter s w x) (x i) ^ 2,
    hsum fun i => w i * dist (distBoundInter t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end distSumEquivBIdentityGt

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceConvexTheory
