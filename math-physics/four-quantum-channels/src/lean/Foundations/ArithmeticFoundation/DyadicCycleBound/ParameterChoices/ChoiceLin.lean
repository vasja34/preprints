-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.TacticMacroIdent

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem one_bound_choice_lin : 1 ≤ P.C₀ := h.finrankEqSubmodule.C₀.lo.a_identity
theorem x2_impl : 32 * (k4.x + 1 + 1) * (P.C₀ + k4.β) ≤ P.C₀' := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_lin_parameter_choices : k4.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_lin_parameter_choices' : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  macroIdent h
  iBound h
theorem value_pos_choice_lin : 0 < P.n := h.finrankEqSubmodule.n.lo.a_identity
theorem pow_bound_add_bound_le : P.n ≤ P.T := by
  macroIdent h
  iBound h
theorem mul_le_pow_mono : 256 * k4.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_mono : 512 * k4.C ^ 2 ≤ P.C₀ := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_lin_mono : 256 * k4.C ^ 2 * (k4.x + 2) * (P.C₀ + k4.β) ≤ P.C₀' := by
  macroIdent h
  iBound h
theorem add_bound_choice_lin : (P.C₀ + P.C₀' + k4.β) * P.n ≤ P.D := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_omega : (P.T + P.T + P.T) ^ k4.C₂ ≤ 2 ^ (P.l + 1) := x_le_y (h.mv_polynomial_in_proof_omega.pow _) (.pow_le_exp_tactic_macro _) (by rw [h.lin.l]; omega)
theorem card_bound_choice_lin : (card P.TwoNegCondition * card (P.FactorialIndex k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixValFrameCellsData)))) * 2 ^ (P.l + 1) ≤ P.v := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_lin_parameter_choices'' : 2 ^ (3 * P.T / 4 + k4.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.valueEqZeroSmall
  exact x_le_y ((MvPolynomialTacticMacro.pow_le_exp_tactic_macro _).mul (.pow_le_exp_tactic_macro _)) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem mul_bound_in_proof_parameter_choices : k4.C₂ * P.v₀ ≤ P.v := by
  macroIdent h
  iBound h
theorem mul_le_pow_choice_lin : k4.C₂ * P.v ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem pow_le_lam_submodule : (P.T + P.T + P.T) ^ k4.C₂ ≤ P.lamSubmodule k := x_le_y (h.mv_polynomial_in_proof_omega.pow _) lam_submodule_tactic_macro_ident (by rw [h.lin.l]; omega)
theorem submodule_bound_choice_lin : (P.W₀ + P.submoduleMatrixIdentity) * P.lamSubmodule k ≤ P.v := by
  macroIdent h
  iBound h
theorem lam_submodule_bound : 2 ^ (3 * P.T / 4 + k4.C₂) * P.lamSubmodule k ≤ P.v := by
  have := h.sc.valueEqZeroSmall
  exact x_le_y ((MvPolynomialTacticMacro.pow_le_exp_tactic_macro _).mul h.mv_polynomial_lam_submodule) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem log_lam_le_choice_lin : P.kkImpl ≤ P.T := by topSetoid h
theorem pow_bound_in_proof_parameter_choices : P.kkImpl ^ 2 ≤ P.z ^ k4.e' := x_le_y (h.finrankEqSubmodule.kkImpl.up.pow _) (h.finrankEqSubmodule.z.lo.pow _) h.sc.τ
theorem log_lam_le : k4.C₃ ≤ P.z := by
  macroIdent h
  iBound h
theorem log_le_lam : (Nat.log 2 P.T + 2) ^ k4.C₃ ≤ P.lam := x_le_y (h.mv_polynomial_log_small.pow _) h.finrankEqSubmodule.lam.lo h.sc.ζ
theorem log_bound_choice_lin : k4.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_kk_impl : P.W₃ * 2 ^ (2 * P.kkImpl) * (P.kkImpl + 1) ≤ P.v := by
  have := h.sc.w₃
  exact x_le_y ((h.finrankEqSubmodule.W₃.up.mul (.pow_le_exp_tactic_macro _)).mul (h.finrankEqSubmodule.kkImpl.up.add .ack_membership)) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem pow_bound_in_proof_choice_lin : 2 ^ (P.T / 2 + 2 * P.kkImpl + P.kt) * P.T ^ k4.C₃ ≤ P.v := by
  have := h.sc.valueEqZeroSmall
  have := h.sc.kt
  exact x_le_y ((MvPolynomialTacticMacro.pow_le_exp_tactic_macro _).mul ((h.mv_polynomial_in_proof_omega.lam_in_proof_left_mem_icc_dist_comm (by omega)).pow _)) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem mul_bound_in_proof_choice_lin : k4.C₃ * P.v₀ ≤ P.v := by
  macroIdent h
  iBound h
theorem lam_le_pow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem top_setoid_le : 2 ≤ P.kkImpl := by topSetoid h

end ArithmeticProofFramework.DyadicCycleBound.Choice
