-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ValCondition
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.AckMembership

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

theorem imp_intermediate_field (h : PermConditionSubmoduleSpanCondition) (x : ℕ) : ∃ n₀ β K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C → 32 * (x + 1) * (C + β) ≤ C' →
    n₀ * (C + C') ^ 3 ≤ n → ∃ φ, ValConditionEqualityGadgets x K C C' β n φ := by
  obtain ⟨n₁, β, H⟩ := h (6 * (x + 1)) (by omega)
  obtain ⟨b₀, hb⟩ := @pow_ge Val.aevalEqZeroSValid (2 * (6 * (x + 1)) * β) 1
  refine ⟨n₁ + 6 * (x + 1) * (b₀ + 11), β, 8 * (48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) + 6 * (x + 1), by omega,
    fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := le_trans (Nat.mul_pos (by omega) (by omega)) hC'
  have h2 := Nat.mul_le_mul_left (6 * (x + 1) * (b₀ + 11)) (Nat.pow_pos (n := 3) (show 0 < C + C' by omega))
  rw [add_mul] at hn
  obtain ⟨B, hG, hB⟩ := exists_valuation_condition_spec (I := fun y : Fin 4 → Fin (2 ^ n) => y 0 = y 2 ∧ y 1 = y 3)
    (H C C' n hC h1 (by omega)) (add_mul ..).le
  have h3 : b₀ + 11 ≤ n / (6 * (x + 1)) := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
  refine mvPowerSeriesImpIntermediateField.spec_hc hG hB hC hC' (b := n / (6 * (x + 1))) (by omega) (Nat.mul_div_le ..) ?_ rfl
  have h4 := hb (n / (6 * (x + 1))) (by omega)
  have h5 := Nat.lt_mul_div_succ n (show 0 < 6 * (x + 1) by omega)
  generalize n / (6 * (x + 1)) = b at *
  have h6Impl : β * n ≤ 2 * (6 * (x + 1)) * β * b :=
    (Nat.mul_le_mul_left β (h5.le.trans (Nat.mul_le_mul_left _ (show b + 1 ≤ 2 * b by omega)))).trans_eq (by ring)
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, pow_add, pow_one] at h4 ⊢
  omega

end
end ArithmeticProofFramework.DyadicCycleBound
