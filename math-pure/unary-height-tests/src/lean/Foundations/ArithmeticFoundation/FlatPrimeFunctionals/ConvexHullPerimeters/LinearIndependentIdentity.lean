-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialDistinct
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SLePolynomial

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem linear_independent_identity (F : Flat) [Nonempty V] {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → EuclideanPlane) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane), Function.Surjective node →
      s + (∑ b, sinInProof (reduceOrder node pos b)) * Real.log (Fintype.card W) ≤
        F.val (labelledTensor (T.inrNode node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) := by
  rcases (vleft_nonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, hNeInProof, hvalImpl⟩ := polynomial_distinct_polynomial F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, hNeInProof, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) hvalImpl⟩
    linarith [IsCompactConvexHullConvexHullMinTheory.s_le_polynomial F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, vleft_eq_range]
    exact dist_bound_exists_flat (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have hReduceOrderEqRange : ∀ b : B, reduceOrder id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.const _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [hReduceOrderEqRange, value_eq_zero_exists_flat, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, hNeInProof⟩ := IsCompactConvexHullConvexHullMinTheory.value_ne_zero_node_convex_hull (IsCompactConvexHullConvexHullMinTheory.value_ne_zero_node_gt_add h0 1)
  exact ⟨1, one_pos, u, θ, hθ, hNeInProof, le_trans (by simp only [Nat.cast_one]; linarith) (F.value_nonneg_labelled_tensor _)⟩

end ArithmeticProofFramework.FlatRealization
