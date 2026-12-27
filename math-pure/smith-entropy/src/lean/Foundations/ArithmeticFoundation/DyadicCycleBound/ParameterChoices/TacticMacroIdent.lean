-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.Small

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem bound_first_dimension : MvPolynomialTacticMacro P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.n₁
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem unfold_mv_polynomial_tactic_macro_ident_parameter_choices : IdealMvPolynomialTacticMacro P.n₁ (g.Γ + g.p + P.T) := by
  have : IdealMvPolynomialTacticMacro (0 + 3) 0 := .a_identity_two_pow_pos (by omega)
  unfold PowBoundAddBoundLamSqLeData.n₁
  choiceTacticMacroIdent h
  choiceParameterChoices h
theorem bound_second_height : MvPolynomialTacticMacro (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.y₂
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem unfold_mv_polynomial_tactic_macro_ident : IdealMvPolynomialTacticMacro (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : IdealMvPolynomialTacticMacro (k.a * P.I₁ + 2) 0 := .a_identity_two_pow_pos (by omega)
  have : IdealMvPolynomialTacticMacro P.q₁ 0 := .a_identity_two_pow_pos (by topSetoid h)
  have := IdealMvPolynomialTacticMacro.log_le_nat_abs (2 ^ (P.l + 1))
  unfold PowBoundAddBoundLamSqLeData.y₂
  choiceTacticMacroIdent h
  choiceParameterChoices h
theorem mv_polynomial_in_proof_pre_in_proof : MvPolynomialTacticMacro (P.preInProof k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.preInProof
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h

theorem bound_second_dimension : MvPolynomialTacticMacro (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.bound_second_height
  unfold PowBoundAddBoundLamSqLeData.n₂
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem unfold_mv_polynomial_parameter_choices : IdealMvPolynomialTacticMacro (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.unfold_mv_polynomial_tactic_macro_ident
  have : IdealMvPolynomialTacticMacro (P.α k + 3) 0 := .a_identity_two_pow_pos (by omega)
  unfold PowBoundAddBoundLamSqLeData.n₂
  choiceParameterChoices h
theorem mv_polynomial_in_proof_linear_independent_cond : MvPolynomialTacticMacro (P.linearIndependentCond k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.bound_second_dimension
  unfold PowBoundAddBoundLamSqLeData.linearIndependentCond
  submoduleMembershipTacticMacroIdent h
theorem bound_independence : MvPolynomialTacticMacro (P.linearIndependentCondPreLam k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold PowBoundAddBoundLamSqLeData.linearIndependentCondPreLam
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem bound_second_denominator : MvPolynomialTacticMacro (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.q₂
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_card_submodule : MvPolynomialTacticMacro (P.cardSubmodule k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.mv_polynomial_card_small
  unfold PowBoundAddBoundLamSqLeData.cardSubmodule
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_lam_submodule : MvPolynomialTacticMacro (P.lamSubmodule k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.mv_polynomial_card_submodule
  have := h.mv_polynomial_in_proof_linear_independent_cond
  unfold PowBoundAddBoundLamSqLeData.lamSubmodule
  submoduleMembershipTacticMacroIdent h
omit h in
theorem lam_submodule_tactic_macro_ident : IdealMvPolynomialTacticMacro (P.lamSubmodule k) (P.l + 1) := by
  unfold PowBoundAddBoundLamSqLeData.lamSubmodule PowBoundAddBoundLamSqLeData.cardSubmodule
  exact card_in_proof_parameter_choices.lam_in_proof_left_mem_icc_dist_comm ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem mv_polynomial_lam_submodule_tactic_macro_ident : MvPolynomialTacticMacro (logLeNatAbs (P.lamSubmodule k)) (3 * g.ν) := h.mv_polynomial_lam_submodule.log_le_nat_abs (h.small (by topSetoid h))
theorem bound_height_false : MvPolynomialTacticMacro (P.logHeightLeFinrankPreLam k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.bound_second_denominator; have := h.mv_polynomial_in_proof_linear_independent_cond; have := h.mv_polynomial_card_small_parameter_choices; have := h.mv_polynomial_card_submodule
  simp only [PowBoundAddBoundLamSqLeData.logHeightLeFinrankPreLam, PowBoundAddBoundLamSqLeData.linearIndependentInProof, Bool.cond_false]
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem bound_height_true : MvPolynomialTacticMacro (P.logHeightLeFinrankPreLam k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.bound_second_denominator; have := h.mv_polynomial_in_proof_linear_independent_cond; have := h.mv_polynomial_card_small_parameter_choices; have := h.mv_polynomial_card_submodule
  simp only [PowBoundAddBoundLamSqLeData.logHeightLeFinrankPreLam, PowBoundAddBoundLamSqLeData.linearIndependentInProof, Bool.cond_true]
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_parameter_choices : MvPolynomialTacticMacro P.submoduleMvPolynomial (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold PowBoundAddBoundLamSqLeData.submoduleMvPolynomial
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem bound_polynomial : MvPolynomialTacticMacro (P.mvPolynomialPreLam k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.card_in_proof_small; have := h.mv_polynomial_card_small_card
  unfold PowBoundAddBoundLamSqLeData.mvPolynomialPreLam
  submoduleMembershipTacticMacroIdent h

macro "macroIdent " h:ident : tactic => `(tactic|
  (choiceTacticMacroIdent $h
   have := Choice.mv_polynomial_card_small_card $h; have := Choice.mv_polynomial_card_card $h; have := Choice.mv_polynomial_card_small $h; have := Choice.mv_polynomial_card_small_parameter_choices $h
   have := Choice.card_in_proof_small $h; have := Choice.bound_first_dimension $h; have := Choice.unfold_mv_polynomial_tactic_macro_ident_parameter_choices $h; have := Choice.bound_second_height $h
   have := Choice.unfold_mv_polynomial_tactic_macro_ident $h; have := Choice.mv_polynomial_in_proof_pre_in_proof $h; have := Choice.bound_second_dimension $h; have := Choice.unfold_mv_polynomial_parameter_choices $h
   have := Choice.mv_polynomial_in_proof_linear_independent_cond $h; have := Choice.bound_independence $h; have := Choice.bound_second_denominator $h; have := Choice.mv_polynomial_card_submodule $h
   have := Choice.mv_polynomial_lam_submodule $h; have := Choice.mv_polynomial_in_proof_parameter_choices $h; have := Choice.bound_polynomial $h))

theorem bound_second_size : MvPolynomialTacticMacro (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.bound_height_false; have := h.bound_height_true
  simp only [PowBoundAddBoundLamSqLeData.p₂]
  macroIdent h
  submoduleMembershipTacticMacroIdent h
theorem bound_second_exponent : MvPolynomialTacticMacro (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [PowBoundAddBoundLamSqLeData.p₂]
  macroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_tactic_macro_ident_parameter_choices'' : MvPolynomialTacticMacro (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.p₂]
  macroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_pre : MvPolynomialTacticMacro (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change MvPolynomialTacticMacro (0 + (0 + P.submoduleMvPolynomial * P.kkImpl)) _
  macroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_pre_tactic_macro_ident_parameter_choices : MvPolynomialTacticMacro (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.bound_second_size
  change MvPolynomialTacticMacro (P.mvPolynomialPreLam k + ((P.p₂ k).s + 10 * (P.submoduleMvPolynomial * P.kkImpl + 1))) _
  macroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_pre_parameter_choices : MvPolynomialTacticMacro (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.bound_second_exponent
  change MvPolynomialTacticMacro (0 + ((P.p₂ k).α + 0)) _
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_pre_tactic_macro_ident : MvPolynomialTacticMacro (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.mv_polynomial_in_proof_tactic_macro_ident_parameter_choices''
  change MvPolynomialTacticMacro (P.mvPolynomialPreLam k + ((P.p₂ k).S + (P.submoduleMvPolynomial * P.kkImpl + 1))) _
  macroIdent h
  submoduleMembershipTacticMacroIdent h

theorem bound_epsilon : MvPolynomialTacticMacro (P.p k k4).ep_impl (g.ζ + g.ν) := by
  change MvPolynomialTacticMacro (3 * P.subringInProof + 0 + (3 * P.subringInProof + 0 + P.lam) + 0) _
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem bound_coefficient : MvPolynomialTacticMacro (P.p k k4).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.mv_polynomial_pre_tactic_macro_ident; have := h.mv_polynomial_pre; have := h.mv_polynomial_lam_submodule_tactic_macro_ident
  change MvPolynomialTacticMacro (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (2 ^ (P.l + 1)) + 0 + (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (P.lamSubmodule k) + 0 +
    P.z ^ 2 * P.lam * k4.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem bound_first_size : MvPolynomialTacticMacro (P.p k k4).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.mv_polynomial_pre_tactic_macro_ident; have := h.mv_polynomial_pre_tactic_macro_ident_parameter_choices; have := h.mv_polynomial_lam_submodule_tactic_macro_ident
  change MvPolynomialTacticMacro (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (2 ^ (P.l + 1)) + 0 + (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (P.lamSubmodule k) + 0 +
    P.z ^ 2 * P.lam * k4.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_tactic_macro_ident_parameter_choices : MvPolynomialTacticMacro (P.p k k4).α (g.p + 12 * g.τ) := by
  have := h.mv_polynomial_pre_parameter_choices
  have : MvPolynomialTacticMacro (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.finrankEqSubmodule.v.up.eval_le_pow (.pow_le_exp_tactic_macro _)).mono (by topSetoid h)
  have : MvPolynomialTacticMacro (P.v / P.lamSubmodule k) (g.p + 5 * g.ζ) := (h.finrankEqSubmodule.v.up.eval_le_pow lam_submodule_tactic_macro_ident).mono (by topSetoid h)
  change MvPolynomialTacticMacro (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.lamSubmodule k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_tactic_macro_ident_parameter_choices' : MvPolynomialTacticMacro (P.p k k4).S (g.Ω + 9 * g.ζ) := by
  change MvPolynomialTacticMacro (k4.C₂ * P.subringInProof * P.v + 0 + (k4.C₂ * P.subringInProof * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h

theorem mv_polynomial_frame_frame : MvPolynomialTacticMacro (P.frameFrame k) (10 * g.ζ + 3 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.frameFrame PowBoundAddBoundLamSqLeData.i₁ PowBoundAddBoundLamSqLeData.k₁
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_tactic_macro_ident : MvPolynomialTacticMacro (P.r k k4) (12 * g.ζ) := by
  have := h.mv_polynomial_frame_frame; have := h.bound_epsilon
  unfold PowBoundAddBoundLamSqLeData.r
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h

end ArithmeticProofFramework.DyadicCycleBound.Choice
