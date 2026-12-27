-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition
import TensorFoundation.TensorValuationMetrics.SumIteEqOfMemAddRight

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

open MulUnusedSectionVarsTheory DyadicCycleBound

variable {k D : ℕ}

private theorem exists_filter_identity_add_one_ne_zero (S : BinaryVector k → Prop) [DecidablePred S] {c : BinaryVector k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * matrixTensorValuationMetrics ℝ k ξ u) (g : BinaryVector k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * matrixTensorValuationMetrics ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem minpoly_distinct (g : Fin D → BinaryVector k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, matrixTensorValuationMetrics ℝ k ξ (g p) ≤ D) (S : BinaryVector k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := cast_add_eq_v fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have expConditionPowIffAdd : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := exists_filter_identity_add_one_ne_zero S hc 0
    simp only [add_zero, ite_true, sum_const_zero, matrix_identity_mv_polynomial_polynomial _ (0 : BinaryVector k), matrix_eq_one_sum_ite_eq_of_mem_add_right, mul_one] at this
    linarith
  have hMatrixBound : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, matrixTensorValuationMetrics ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, matrix_eq_one_sum_ite_eq_of_mem_add_right]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at hMatrixBound
  simp only [exists_filter_identity_add_one_ne_zero S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left hMatrixBound (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * expConditionPowIffAdd + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem min_le_add (g : Fin D → BinaryVector k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, matrixTensorValuationMetrics ℝ k ξ (g p) ≤ D) (S : BinaryVector k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : BinaryVector k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := minpoly_distinct g hg S
  have hCutEqMin : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : BinaryVector k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have coeffExistsEvalIdentity : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [hCutEqMin, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast coeffExistsEvalIdentity.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : BinaryVector k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have hminImpl : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← coeffExistsEvalIdentity]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D hminImpl]

theorem not_true_filter_false (hD : 0 < D) {g : Fin D → Fin k → NumberFieldLamCondition}
    (hg : ∀ (S : (Fin k → NumberFieldLamCondition) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → NumberFieldLamCondition) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → NumberFieldLamCondition) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → NumberFieldLamCondition) (hu : S u) : S v := by
  classical
  by_contra hvImpl
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem pow_iff_add (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → NumberFieldLamCondition, Submodule.span NumberFieldLamCondition (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → NumberFieldLamCondition) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → NumberFieldLamCondition) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := range_eq_top_sum_ite_eq_of_mem_add_right (k := a * a) a le_rfl
  have hexpImpl := fun S [DecidablePred S] => min_le_add g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, hexpImpl⟩
  refine not_true_filter_false (by positivity) hexpImpl (· ∈ Submodule.span NumberFieldLamCondition (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory
