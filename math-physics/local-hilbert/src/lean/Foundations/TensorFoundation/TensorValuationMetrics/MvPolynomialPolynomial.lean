-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.AddCommMonoidEquivFinOfCardEq
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def mvPolynomialPolynomialSubmodule (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma matrix_identity_mv_polynomial_polynomial_tensor_valuation_metrics (x x' y : BinaryVector n) : matrixTensorValuationMetrics K n (x + x') y = matrixTensorValuationMetrics K n x y * matrixTensorValuationMetrics K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [matrixTensorValuationMetrics, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma matrix_identity_mv_polynomial_polynomial (x y : BinaryVector n) : matrixTensorValuationMetrics K n x y = matrixTensorValuationMetrics K n y x := by simp only [matrixTensorValuationMetrics, mul_comm]
lemma matrix_identity_tensor_valuation_metrics (x y y' : BinaryVector n) : matrixTensorValuationMetrics K n x (y + y') = matrixTensorValuationMetrics K n x y * matrixTensorValuationMetrics K n x y' := by
  simp only [matrix_identity_mv_polynomial_polynomial x, matrix_identity_mv_polynomial_polynomial_tensor_valuation_metrics]
lemma matrix_identity_mv_polynomial_polynomial_z_mod (x y : BinaryVector n) : ∃ b, matrixTensorValuationMetrics K n x y = mvPolynomialPolynomialSubmodule K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma matrix_eq_one_mv_polynomial_polynomial (x y : BinaryVector n) : matrixTensorValuationMetrics K n x y * matrixTensorValuationMetrics K n x y = 1 := by
  obtain ⟨b, h⟩ := matrix_identity_mv_polynomial_polynomial_z_mod (K := K) x y; cases b <;> simp [h, mvPolynomialPolynomialSubmodule]
lemma matrix_identity_z_mod (h2 : (2:K) ≠ 0) (x y : BinaryVector n) :
    ∑ t, (2 ^ n)⁻¹ * matrixTensorValuationMetrics K n x t * matrixTensorValuationMetrics K n t y = adjoinEqTop (x = y) := by
  simp only [mul_assoc, ← mul_sum, matrix_identity_mv_polynomial_polynomial _ y]
  by_cases h : x = y
  · simp [h, matrix_eq_one_mv_polynomial_polynomial, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : matrixTensorValuationMetrics K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [matrixTensorValuationMetrics, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => matrixTensorValuationMetrics K n (x + y) t
  simp only [Equiv.coe_addRight, matrix_identity_tensor_valuation_metrics, e, ← sum_mul] at this
  simp only [← matrix_identity_mv_polynomial_polynomial_tensor_valuation_metrics, h, value_eq_zero_equivalence_loc]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, matrixTensorValuationMetrics K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end MulUnusedSectionVarsTheory
