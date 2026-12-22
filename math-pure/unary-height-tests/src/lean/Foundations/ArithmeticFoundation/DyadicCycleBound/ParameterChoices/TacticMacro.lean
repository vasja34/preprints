-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LogImpl

def MvPolynomialTacticMacro (x n : ℕ) : Prop := x ≤ 2 ^ n
def IdealMvPolynomialTacticMacro (x n : ℕ) : Prop := 2 ^ n ≤ x
def LogConditionTacticMacro (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem LogConditionTacticMacro.up (h : LogConditionTacticMacro x n) : MvPolynomialTacticMacro x n := le_of_eq h
theorem LogConditionTacticMacro.lo (h : LogConditionTacticMacro x n) : IdealMvPolynomialTacticMacro x n := ge_of_eq h

theorem x_le_y (hx : MvPolynomialTacticMacro x n) (hy : IdealMvPolynomialTacticMacro y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem valuation_lt_one_tactic_macro (hx : MvPolynomialTacticMacro x n) (hy : IdealMvPolynomialTacticMacro y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem MvPolynomialTacticMacro.mono (hx : MvPolynomialTacticMacro x n) (h : n ≤ m) : MvPolynomialTacticMacro x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem IdealMvPolynomialTacticMacro.mono (hx : IdealMvPolynomialTacticMacro x n) (h : m ≤ n) : IdealMvPolynomialTacticMacro x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem MvPolynomialTacticMacro.lam_in_proof_left_mem_icc_dist_comm (hy : MvPolynomialTacticMacro y n) (h : x ≤ y) : MvPolynomialTacticMacro x n := h.trans hy
theorem IdealMvPolynomialTacticMacro.lam_in_proof_left_mem_icc_dist_comm (hx : IdealMvPolynomialTacticMacro x n) (h : x ≤ y) : IdealMvPolynomialTacticMacro y n := hx.trans h

theorem MvPolynomialTacticMacro.aeval_iff : MvPolynomialTacticMacro 0 0 := Nat.zero_le _
theorem MvPolynomialTacticMacro.ack_membership : MvPolynomialTacticMacro 1 0 := le_rfl
theorem MvPolynomialTacticMacro.star_identity : MvPolynomialTacticMacro 2 1 := le_rfl
theorem MvPolynomialTacticMacro.mv_polynomial_of_nat (n : ℕ) : MvPolynomialTacticMacro (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem MvPolynomialTacticMacro.pow_le_exp_tactic_macro (n : ℕ) : MvPolynomialTacticMacro (2 ^ n) n := le_rfl
theorem MvPolynomialTacticMacro.add (hx : MvPolynomialTacticMacro x n) (hy : MvPolynomialTacticMacro y m) : MvPolynomialTacticMacro (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold MvPolynomialTacticMacro at *
  omega
theorem MvPolynomialTacticMacro.mul (hx : MvPolynomialTacticMacro x n) (hy : MvPolynomialTacticMacro y m) : MvPolynomialTacticMacro (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem MvPolynomialTacticMacro.pow (hx : MvPolynomialTacticMacro x n) (k : ℕ) : MvPolynomialTacticMacro (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem MvPolynomialTacticMacro.eval_le_pow (hx : MvPolynomialTacticMacro x n) (hy : IdealMvPolynomialTacticMacro y m) : MvPolynomialTacticMacro (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem MvPolynomialTacticMacro.log_bound_tactic_macro (hx : MvPolynomialTacticMacro x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem MvPolynomialTacticMacro.log_le_nat_abs (hx : MvPolynomialTacticMacro x n) (hn : MvPolynomialTacticMacro (n + 1) m) : MvPolynomialTacticMacro (logLeNatAbs x) (3 * m) :=
  (hn.lam_in_proof_left_mem_icc_dist_comm (Nat.succ_le_succ hx.log_bound_tactic_macro)).pow 3

theorem IdealMvPolynomialTacticMacro.a_identity_two_pow_pos (h : 1 ≤ x) : IdealMvPolynomialTacticMacro x 0 := h
theorem IdealMvPolynomialTacticMacro.a_identity (h : IdealMvPolynomialTacticMacro x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem IdealMvPolynomialTacticMacro.pow_le_exp_tactic_macro (n : ℕ) : IdealMvPolynomialTacticMacro (2 ^ n) n := le_rfl
theorem IdealMvPolynomialTacticMacro.mul (hx : IdealMvPolynomialTacticMacro x n) (hy : IdealMvPolynomialTacticMacro y m) : IdealMvPolynomialTacticMacro (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem IdealMvPolynomialTacticMacro.pow (hx : IdealMvPolynomialTacticMacro x n) (k : ℕ) : IdealMvPolynomialTacticMacro (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem IdealMvPolynomialTacticMacro.eval_le_pow (hx : IdealMvPolynomialTacticMacro x n) (hy : MvPolynomialTacticMacro y m) (h0 : 0 < y) (h : m ≤ n) : IdealMvPolynomialTacticMacro (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem IdealMvPolynomialTacticMacro.log_le_nat_abs (x : ℕ) : IdealMvPolynomialTacticMacro (logLeNatAbs x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_identity_parameter_choices (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem max_identity_tactic_macro (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem max_identity_symm (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "macroTactic" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply LogConditionTacticMacro.up; assumption) | exact MvPolynomialTacticMacro.aevalIff | exact MvPolynomialTacticMacro.ackMembership | exact MvPolynomialTacticMacro.starIdentity | exact MvPolynomialTacticMacro.mv_polynomial_of_nat _
  | apply MvPolynomialTacticMacro.add | apply MvPolynomialTacticMacro.mul | exact MvPolynomialTacticMacro.pow_le_exp_tactic_macro _ | apply MvPolynomialTacticMacro.pow | (apply MvPolynomialTacticMacro.eval_le_pow; on_goal 2 => assumption))
macro "macroTacticTacticMacro" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply LogConditionTacticMacro.lo; assumption) | apply IdealMvPolynomialTacticMacro.mul | exact IdealMvPolynomialTacticMacro.pow_le_exp_tactic_macro _ | apply IdealMvPolynomialTacticMacro.pow)

end ArithmeticProofFramework.DyadicCycleBound.LogImpl
