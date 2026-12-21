-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubStep
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Cells
variable {c : TopIntSmulSubData M} {π : ℤ → M.toSubmoduleSystem.subalgebraEnd}

theorem sub_le_step (evalDistinct : ∀ m, Sub.subRealValuedLattice (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.subRealValuedLattice (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [L2Filtration.step_eq_bot]
  · rw [evalDistinct, L2Filtration.step_bound_in_proof (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem step_eq_bot_nat_abs_le_step (support_identity : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.subRealValuedLattice (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).subRealValuedLattice (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, RadialMetricAction.zero_smul', L2Filtration.const_identity_top_comap_bound_const_data, L2Filtration.const_eq_bot_comp_step (by simpa using hb), Sub.sub_eq_bot_sub_is_compl]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [L2Filtration.step_bound_in_proof (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, FiniteMassSubmoduleSystem.sub_identity_sub_is_compl]
    refine iSup_eq_bot.2 fun i => ?_
    rw [FiniteMassSubmoduleSystem.sub_identity_sub_is_compl]
    exact iSup_eq_bot.2 fun hi => by rw [← mul_identity_kill_scalar, support_identity m i (lt.trans_le hi).ne, bot_identity]

theorem step_bound_in_proof_nat_abs_le_step (support_identity : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.subRealValuedLattice (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).subRealValuedLattice (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← a_identity_kill_scalar (x.step a ⊓ _), ← total]
  refine sum_le_b fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (monotone_l_le _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (monotone_l_le _ inf_le_right).trans ((step_eq_bot_nat_abs_le_step support_identity steps n hb).trans_le bot_le)

theorem nat_abs_le_step (evalDistinct : ∀ m, Sub.subRealValuedLattice (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).subRealValuedLattice (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.shift (n * m : ℤ)).step a).subRealValuedLattice (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := L2Filtration.step_bound_in_proof_sq_eq_sq_value_nonneg_le x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [L2Filtration.nat_abs_eq_step, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((monotone_l_le _ le_top).trans (sub_le_step evalDistinct n m))).trans box
end Cells

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
