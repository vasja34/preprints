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

theorem i1_impl : 1 ≤ P.I₂ := by topSetoid h
theorem i2_impl : P.α k + 3 ≤ 2 ^ P.I₂ := by
  macroIdent h
  iBound h
theorem i3_impl : 1 ≤ P.Ci := h.finrankEqSubmodule.Ci.lo.a_identity
theorem i4_impl : k.K * P.Ci ≤ P.logConditionMatrixSubmoduleMvPolynomialCondition := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_h_add_identity : k.n₀ * (P.Ci + P.logConditionMatrixSubmoduleMvPolynomialCondition) ^ 3 ≤ P.subringMatrixIdentity := by
  macroIdent h
  iBound h
theorem pow_divisibility : P.subringMatrixIdentity ∣ 2 ^ P.l₂ := by
  rw [h.finrankEqSubmodule.subringMatrixIdentity]
  exact pow_dvd_pow _ (by topSetoid h)
theorem mul_le_pow_parameter_choices : k.K * P.subringMatrixIdentity ≤ 2 ^ P.l₂ := by
  macroIdent h
  iBound h
theorem add_bound_choice_cond_false : k.K * (P.Ci + P.logConditionMatrixSubmoduleMvPolynomialCondition) * P.subringMatrixIdentity ≤ P.D₁ := by
  macroIdent h
  iBound h
theorem one_bound_parameter_choices : 1 ≤ P.γ₂ := h.finrankEqSubmodule.γ₂.lo.a_identity
theorem pow_bound_in_proof_gcongr : P.γ₂ ≤ 2 ^ P.I₂ := by
  macroIdent h
  iBound h
theorem pow_strict_bound_choice_cond_false : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.hAddIdentity := by
  rw [h.lin.hAddIdentity]
  macroIdent h
  iBound h
theorem one_bound_choice_cond_false : 1 ≤ P.y₂ k := h.unfold_mv_polynomial_tactic_macro_ident.a_identity
theorem card_bound_choice_cond_false : card (P.LstLst k) ≤ P.y₂ k := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_linear_independent_in_proof : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_cond_false : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_linear_independent_cond : P.c₂ + P.W₀ * 2 ^ P.T * P.linearIndependentCond k * (4 * (k.K * 2 ^ P.l₂ * logLeNatAbs (2 ^ P.l₂)) + 3) + P.s ≤ P.logConditionMatrixIdentity := by
  macroIdent h
  iBound h
theorem small_in_proof : (signTypeSignTypeDivLeDivLeft k.K P.Ci P.logConditionMatrixSubmoduleMvPolynomialCondition P.l₂).SignIdentityWittVectorCondition P.logConditionMatrixIdentity (P.W₀ * 2 ^ P.T * P.linearIndependentCond k) P.σ₂ := by
  have : IdealMvPolynomialTacticMacro (P.Ci * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    (h.finrankEqSubmodule.Ci.lo.mul (.pow_le_exp_tactic_macro _)).eval_le_pow h.small_in_proof_small.K h.K (by topSetoid h)
  have : IdealMvPolynomialTacticMacro (P.logConditionMatrixSubmoduleMvPolynomialCondition * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    (h.finrankEqSubmodule.logConditionMatrixSubmoduleMvPolynomialCondition.lo.mul (.pow_le_exp_tactic_macro _)).eval_le_pow h.small_in_proof_small.K h.K (by topSetoid h)
  simp only [AddMonoidAlgebraData.SignIdentityWittVectorCondition, signTypeSignTypeDivLeDivLeft]
  macroIdent h
  constructor <;> iBound h
theorem card_le_pow_choice_cond_false :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.LstLst k) * 2 ^ P.T₂)) ≤ P.logConditionLinearIndependentInProof * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_mono_submodule_loc_arg_data : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.logConditionKkImpl * 2 ^ (k.a * P.I₂ + 1) := by
  macroIdent h
  iBound h
theorem linear_independent_le_pow : ∀ b, 2 * (P.linearIndependentInProof b * (2 ^ (k.a * P.I₂ + 1) + card (P.LstPreLam k)) + P.cardSubmodule k + 1) ≤ 2 ^ P.Λ := by
  macroIdent h
  rintro (_ | _) <;> simp only [PowBoundAddBoundLamSqLeData.linearIndependentInProof, Bool.cond_false, Bool.cond_true] <;> iBound h
theorem pow_strict_bound_parameter_choices : P.linearIndependentCond k < 2 ^ P.Λ := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_of_real_identity : P.q₂ k ≤ 2 ^ P.Λ := by
  macroIdent h
  iBound h
theorem mul_le_submodule : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.submoduleMatrixIdentity * 2 ^ P.T) := by
  macroIdent h
  iBound h
theorem submodule_bound_choice_cond_false : (P.W₀ + P.submoduleMatrixIdentity + 1) * P.T ^ 5 ≤ P.x₂ := by
  macroIdent h
  iBound h
theorem pow_bound_in_proof_choice_cond_false_parameter_choices : P.x₂ ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem mul_le_pow_choice_cond_false : P.W₀ * P.linearIndependentCond k ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem mv_polynomial_bound_choice_cond_false : P.c + P.mvPolynomialPreLam k * 2 ^ P.T ≤ P.c₂ := by
  macroIdent h
  iBound h

theorem inr_le_card : P.D₁ * P.linearIndependentCondPreLam k + P.linearIndependentCondPreLam k < 2 ^ P.d := by
  macroIdent h
  iBound h
theorem has_deriv_at_gt_eval : 2 ^ P.d ≤ P.D := h.finrankEqSubmodule.D.lo
theorem mul_identity_card_gt_le : card (P.LstPreLam k) + (P.frameFrame k + 1) * (P.d + 1) + 3 ≤ P.kkImpl := by
  have := h.mv_polynomial_frame_frame
  macroIdent h
  iBound h
theorem mul_le_pow : 2 * P.submoduleMvPolynomial ≤ P.W₃ * 2 ^ (2 * P.kkImpl) := by
  have := h.sc.w₃
  exact x_le_y (MvPolynomialTacticMacro.star_identity.mul h.mv_polynomial_in_proof_parameter_choices) (h.finrankEqSubmodule.W₃.lo.mul (.pow_le_exp_tactic_macro _)) (by topSetoid h)
theorem valuation_identity_choice_cond_false : P.c + (P.mvPolynomialPreLam k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.submoduleMvPolynomial * P.kkImpl + 1) * 2 ^ P.T + P.s ≤ P.logConditionMatrixIdentity := by
  have := h.mv_polynomial_in_proof_tactic_macro_ident_parameter_choices''
  macroIdent h
  iBound h

end ArithmeticProofFramework.DyadicCycleBound.Choice
