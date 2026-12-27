-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section

structure PairFilterLogUpdateCommData (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  inlUniformBounds : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma pow_bound_in_proof_pair_filter_log_update_comm_data (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma sqrt_bound {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    PairFilterLogUpdateCommData c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have zeroMembershipPairFilterLogUpdateCommData : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact sub_in_proof_enc_le_add_left (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (pow_bound_in_proof_pair_filter_log_update_comm_data c I).trans (sub_in_proof_enc_le_add_left (by omega))
  have z2Impl : 2 ≤ z := le_trans (sub_in_proof_enc_le_add_left hI : 2 ^ 1 ≤ _) (zeroMembershipPairFilterLogUpdateCommData.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨z2Impl⟩
  have zzImpl : z ≤ z ^ 1 := (pow_one z).ge
  have existsEqNegOfNatSmul : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans zeroMembershipPairFilterLogUpdateCommData
  have cardIdentityEqZero : d * 2 ≤ z ^ (d + 2) := cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority _) (a_le_pow_inst_fintype_priority _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (pow_bound_in_proof_inst_fintype_priority h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact sub_in_proof_enc_le_add_left (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨z2Impl, fun α hα => ?_, zeroMembershipPairFilterLogUpdateCommData.trans_eq (pow_one z), top (cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority c) existsEqNegOfNatSmul) cardIdentityEqZero) zzImpl) (by omega),
    top (cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority zc (a_le_pow_inst_fintype_priority c)) cardIdentityEqZero) (add_le_pow_inst_fintype_priority zzImpl le_rfl)) (by omega),
    top (cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority c) zeroMembershipPairFilterLogUpdateCommData) zzImpl) (by omega), top (cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority d) cardIdentityEqZero) zzImpl) (by omega),
    top (add_le_pow_inst_fintype_priority (add_le_pow_inst_fintype_priority (add_le_pow_inst_fintype_priority (cast_matrix_inst_fintype_priority zc (add_le_pow_inst_fintype_priority zzImpl le_rfl)) (a_le_pow_inst_fintype_priority 1)) (cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority d) (cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority 2) zzImpl))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (pow_bound_in_proof_pair_filter_log_update_comm_data c I) (le_trans ?_ (sub_in_proof_enc_le_add_left (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma log_bound {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (sub_in_proof_enc_le_add_left (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (pow_bound_in_proof_pair_filter_log_update_comm_data c I)
    (by positivity)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
