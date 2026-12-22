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

theorem one_mem_pow : 1 ≤ P.I₁ := by topSetoid h
theorem pow_bound_in_proof : 0 + 3 ≤ 2 ^ P.I₁ := by
  macroIdent h
  iBound h
theorem one_bound : 1 ≤ P.Co := h.finrankEqSubmodule.Co.lo.a_identity
theorem mul_bound_in_proof_choice_succ_le_succ : k.K * P.Co ≤ P.MatrixSubmoduleMvPolynomialCondition := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_matrix_submodule_mv_polynomial_condition : k.n₀ * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) ^ 3 ≤ P.no := by
  macroIdent h
  iBound h
theorem pow_divisibility_choice_succ_le_succ : P.no ∣ 2 ^ (P.l + 1) := by
  rw [h.finrankEqSubmodule.no]
  exact pow_dvd_pow _ (by topSetoid h)
theorem mul_le_pow_choice_succ_le_succ : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  macroIdent h
  iBound h
theorem add_bound_matrix_submodule_mv_polynomial_condition : k.K * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) * P.no ≤ P.D₁ := by
  macroIdent h
  iBound h
theorem one_bound_finrank_eq_submodule : 1 ≤ P.γ₁ := h.finrankEqSubmodule.γ₁.lo.a_identity
theorem pow_bound_in_proof_choice_succ_le_succ_parameter_choices' : P.γ₁ ≤ 2 ^ P.I₁ := by
  macroIdent h
  iBound h
theorem add_lt_mv_polynomial : 6561 + k.a * P.I₁ < 2 ^ P.mvPolynomialMatrixIdentity := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_succ_le_succ : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  macroIdent h
  iBound h
theorem mv_polynomial_bound_choice_succ_le_succ : 6561 + k.a * P.I₁ + P.mvPolynomialMatrixIdentity ≤ P.q₁ := by topSetoid h
theorem add_bound_choice_succ_le_succ_parameter_choices : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.valueEqZeroSmall
  topSetoid h
theorem add_bound_frame_pre : P.l + 1 ≤ P.q₁ := by topSetoid h
theorem matrix_bound_choice_succ_le_succ : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixValFrameCellsData) ≤ P.y := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_succ_le_succ_parameter_choices : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_exp_le_y : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_countable_polynomial :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1))) + 3) + P.s ≤ P.logConditionParameterChoices := by
  macroIdent h
  iBound h
theorem small_in_proof_choice_succ_le_succ : (signTypeSignTypeDivLeDivLeft k.K P.Co P.MatrixSubmoduleMvPolynomialCondition (P.l + 1)).SignIdentityWittVectorCondition P.logConditionParameterChoices (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have : IdealMvPolynomialTacticMacro (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    (h.finrankEqSubmodule.Co.lo.mul (.pow_le_exp_tactic_macro _)).eval_le_pow h.small_in_proof_small.K h.K (by topSetoid h)
  have : IdealMvPolynomialTacticMacro (P.MatrixSubmoduleMvPolynomialCondition * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    (h.finrankEqSubmodule.MatrixSubmoduleMvPolynomialCondition.lo.mul (.pow_le_exp_tactic_macro _)).eval_le_pow h.small_in_proof_small.K h.K (by topSetoid h)
  simp only [AddMonoidAlgebraData.SignIdentityWittVectorCondition, signTypeSignTypeDivLeDivLeft]
  macroIdent h
  constructor <;> iBound h
theorem matrix_le_card_choice_succ_le_succ : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixValFrameCellsData) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.TwoNegCondition) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  macroIdent h
  iBound h
theorem y1_impl : 1 ≤ P.y := h.finrankEqSubmodule.y.lo.a_identity
theorem d0_impl : 0 < P.D₁ := h.finrankEqSubmodule.D₁.lo.a_identity
theorem one_bound_choice_succ_le_succ : P.D₁ ≤ P.D := by
  macroIdent h
  iBound h
theorem submodule_le : P.h ≤ P.logConditionParameterChoices := by
  macroIdent h
  iBound h
theorem submodule_in_proof_choice_succ_le_succ : P.logConditionParameterChoices ≤ P.logConditionMatrixIdentity := by
  macroIdent h
  iBound h

theorem exp_le_y : 0 < P.q := h.finrankEqSubmodule.q.lo.a_identity
theorem l2_impl : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  macroIdent h
  iBound h
theorem exp_le_norm : (P.H + 1) * P.π + P.SubmoduleMatrixCondition * 2 + P.matrixValFrameCellsData ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem log_le_mul : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.ratFuncSubmodule := by
  have : MvPolynomialTacticMacro (Nat.log 2 P.q + 1) g.ν := h.small ((Nat.succ_le_succ h.finrankEqSubmodule.q.up.log_bound_tactic_macro).trans (by topSetoid h))
  macroIdent h
  iBound h
theorem add_bound_choice_succ_le_succ : P.ratFuncSubmodule ≤ (P.H + 1) * P.π := by
  macroIdent h
  iBound h
theorem add_le_pow_choice_succ_le_succ : P.H + 1 ≤ 2 ^ P.b := by
  macroIdent h
  iBound h
theorem power_series_card_le : P.b ≤ P.T := by topSetoid h
theorem power_series : 10 ^ 8 ≤ P.T := by
  macroIdent h
  iBound h
theorem b1_impl : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  macroIdent h
  iBound h
theorem b2_impl : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.SubmoduleMatrixCondition * 2 ^ P.T) := by
  macroIdent h
  iBound h
theorem b3_impl : card (P.FactorialIndex k) ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem b4_impl : (P.k₀ + k.e * P.I₁ + P.SubmoduleMatrixCondition + P.matrixValFrameCellsData + (P.H + 1) * (P.π + card P.TwoNegCondition *
      (2 ^ (k.a * P.I₁ + 1) + card (P.LstMvPolynomial k) + card (P.FactorialIndex k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.mvPolynomialMatrixIdentity +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.pointSubmodule := by
  macroIdent h
  iBound h
theorem point_submodule_le_pow : P.pointSubmodule ≤ 2 ^ P.T := by
  macroIdent h
  iBound h

end ArithmeticProofFramework.DyadicCycleBound.Choice
