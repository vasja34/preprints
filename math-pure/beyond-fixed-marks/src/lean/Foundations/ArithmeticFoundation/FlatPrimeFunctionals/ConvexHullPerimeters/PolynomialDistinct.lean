-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.Polynomial
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLeLog
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ElimPos

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem polynomial_distinct_convex_hull_perimeters (F : Flat) {T : FamImpl B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0) (hy : 0 < Flat.vleft y)
    {D : NodePosSigmaData B} {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.valuationIdentityLength b ⊆ zModGtAdd y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (sinInProof (D.valuationIdentityLength b) - sinInProof (D.posNode t b)) ≤ polynomialRangeRenamingAddSubgroupCondition F T y fun b => convexHull ℝ (D.posNode t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : SignTypeValCondition D (Fin N → Z) (Fin N → W), t.recInProof (T.finrankEqSubmodule N) ≠ 0 ∧
      (∀ i, κ * N * D.filterAffineMap i ≤ t.evalNeTop i) ∧
      ∑ b, t.sumSmallGt b + N * (e₀ - ε') ≤ F.val (labelledTensor (t.recInProof (T.finrankEqSubmodule N)) (D.elimPosSignElimination y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, hNeInProof, hs, hvImpl⟩ := UnusedSectionVarsConvexHullTheory.polynomial_distinct_elim_pos F (UnusedSectionVarsConvexHullTheory.value_ne_zero_elim_pos h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (polynomial_bound_trans F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := UnusedSectionVarsConvexHullTheory.exists_inl_inr t (S := (T.finrankEqSubmodule q).finrankEqSubmodule n) (T := T.finrankEqSubmodule (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (UnusedSectionVarsConvexHullTheory.equiv_identity_shift_add_bot_mem T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.lam_ne_zero hNeInProof, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (hvImpl.trans (F.toTensorValuation.finrank_bound hres _))
    simp only [h1]
    push_cast
    ring

end ArithmeticProofFramework.FlatRealization
