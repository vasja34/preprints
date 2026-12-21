-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FlatHG
import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.AevalNeIdeal

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace IccMaxData
variable {P : Type} (G : IccMaxData P)

theorem mul_identity_dist_nonneg (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p q s) = |r - s| * G.d p q :=
  SubNonnegConvexOnTheory.mul_identity_dist_nonneg G p q hr hs
theorem add_bound_dist_nonneg (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  SubNonnegConvexOnTheory.add_bound_dist_nonneg G p q p' q' hr
theorem convex_on_gt_dist_nonneg (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.a_mem_intermediate_field a b s) :=
  SubNonnegConvexOnTheory.convex_on_gt_dist_nonneg G a b q
theorem differentiable_at_gt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.a_mem_intermediate_field a b s)) r :=
  SubNonnegConvexOnTheory.differentiable_at_gt G a b q h0 h h1

theorem dist_nonneg_dist_nonneg (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.a_mem_intermediate_field a b r))
    (hd : HasDerivAt (fun s => G.d q (G.a_mem_intermediate_field a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.a_mem_intermediate_field a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.IsPositivelyHomogeneous ∧ (∀ O, G.DistLeAdd O → F'.DistLeAdd O) ∧
      ∀ (x : LabelledTensor P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.SupportBoxLogCardLE N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  SubNonnegConvexOnTheory.dist_nonneg_aeval_ne_ideal G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end IccMaxData

end ArithmeticProofFramework
