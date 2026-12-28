-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.ValueEqZero
public import TensorFoundation.TensorValuationMetrics.MvPolynomialPolynomial
public import TensorFoundation.TensorValuationMetrics.LinearOrderKeyCondition

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset

variable {k : ℕ}
lemma support_identity (x y : BinaryVector k) : ∑ t, matrixTensorValuationMetrics ℝ k x t * matrixTensorValuationMetrics ℝ k y t = adjoinEqTop (x = y) * 2 ^ k := by
  rw [← matrix_identity_z_mod two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [matrix_identity_mv_polynomial_polynomial t]; field_simp
lemma matrix_eq_one_sum_ite_eq_of_mem_add_right (x : BinaryVector k) : matrixTensorValuationMetrics ℝ k 0 x = 1 := by simp [matrixTensorValuationMetrics]
lemma cast_add_eq_v (f : BinaryVector k → ℝ) : ∃ c : BinaryVector k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * matrixTensorValuationMetrics ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * matrixTensorValuationMetrics ℝ k ξ v, by simp [matrix_eq_one_sum_ite_eq_of_mem_add_right, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, matrix_identity_mv_polynomial_polynomial _ u]
  rw [← sum_identity_bool u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [matrix_identity_mv_polynomial_polynomial _ v, support_identity]; field_simp
lemma conv (c : BinaryVector k → ℝ) (g : BinaryVector k) :
    ∑ u, (∑ ξ, c ξ * matrixTensorValuationMetrics ℝ k ξ u) * (∑ ξ, c ξ * matrixTensorValuationMetrics ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * matrixTensorValuationMetrics ℝ k ξ g := by
  simp only [sum_mul_sum, matrix_identity_tensor_valuation_metrics]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => adjoinEqTop (ξ = η) * (2 ^ k * (c ξ * c η * matrixTensorValuationMetrics ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← support_identity, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_eq_count_p, sq]

lemma range_eq_top_sum_ite_eq_of_mem_add_right (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → BinaryVector k, ∀ ξ ≠ 0,
    2 * ∑ p, matrixTensorValuationMetrics ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ BinaryVector a × BinaryVector a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : BinaryVector a → BinaryVector a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => matrixTensorValuationMetrics ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => adjoinEqTop (w u = 0) * 2 ^ a) fun u _ => by
      rw [← support_identity]
      refine sum_congr rfl fun v _ => ?_
      simp only [matrix_eq_one_sum_ite_eq_of_mem_add_right, mul_one]
      simp only [matrixTensorValuationMetrics, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [value_eq_zero_convex_hull_perimeters (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [value_eq_zero_convex_hull_perimeters h0, indep_in_proof_tactic_sign_type]; split_ifs <;> simp

end MulUnusedSectionVarsTheory
