-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.ChoiceSuccLeSucc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

section
variable (ε ψ cn)

theorem mv_polynomial_card_matrix_submodule : MvPolynomialTacticMacro (card (P.matrixLst k ε ψ cn).MatrixSubmodule) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.finrankEqSubmodule.H.up.mul h.finrankEqSubmodule.π.up
theorem mv_polynomial_card_tactic_local_macro_parameter_choices : MvPolynomialTacticMacro (card (P.matrixLst k ε ψ cn).MatrixSubmoduleSumProductFormulas) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change MvPolynomialTacticMacro (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition + P.matrixValFrameCellsData)) _
  macroIdentSmall h
  submoduleMembershipTacticMacroIdent h
omit h in
theorem card_eq_pow_tactic_local_macro : card (P.matrixLst k ε ψ cn).SubalgebraValuationSubring = P.H * (P.π * 2 ^ P.l) := by simp
theorem mv_polynomial_card_parameter_choices : MvPolynomialTacticMacro (card (P.matrixLst k ε ψ cn).SubalgebraValuationSubring) (g.Ω + 10 * g.ζ) := by
  rw [card_eq_pow_tactic_local_macro]
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem card_matrix_lst : IdealMvPolynomialTacticMacro (card (P.matrixLst k ε ψ cn).SubalgebraValuationSubring) (g.Ω + 9 * g.ζ + g.ν) := by
  have : IdealMvPolynomialTacticMacro P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.finrankEqSubmodule.H, ← pow_succ, Nat.sub_add_cancel (by topSetoid h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold IdealMvPolynomialTacticMacro
    omega
  rw [card_eq_pow_tactic_local_macro]
  macroIdentSmall h
  choiceParameterChoices h
theorem mv_polynomial_card_tactic_local_macro : MvPolynomialTacticMacro (card (P.matrixLst k ε ψ cn).ValuationSubringInProof) (g.Ω + 11 * g.ζ) := by
  have e : card (P.matrixLst k ε ψ cn).ValuationSubringInProof = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixValFrameCellsData) := by simp
  rw [e]
  macroIdentSmall h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_card_matrix_lst : MvPolynomialTacticMacro (card (P.matrixLst k ε ψ cn).Cc) (g.p + 2 * g.τ) := by
  have e : card (P.matrixLst k ε ψ cn).Cc = card P.TwoNegCondition * card (P.LstMvPolynomial k) +
      (card P.TwoNegCondition * card (P.FactorialIndex k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixValFrameCellsData)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.TwoNegCondition, Fintype.card_prod (P.matrixLst k ε ψ cn).ValuationSubringValuationCondition,
      Fintype.card_prod (Fin P.SubmoduleMatrixCondition), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  macroIdent h
  submoduleMembershipTacticMacroIdent h
end

omit h in
theorem frame_frame_strict_bound : P.frameFrame k < P.r k k4 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem frame_identity_tactic_local_macro {j : ℕ} (hj : P.frameFrame k ≤ j) : (P.frameInProof k).H j = P.h := by
  have : P.i₁ k ≤ P.frameFrame k := Nat.le_add_right ..
  simp only [PowBoundAddBoundLamSqLeData.frameInProof]
  split_ifs <;> omega

theorem frame_lt_pow (j : ℕ) : (P.frameInProof k).H j < 2 ^ P.w := by
  simp only [PowBoundAddBoundLamSqLeData.frameInProof]
  choiceTacticMacroIdent h
  split_ifs <;> iBound h

omit h in
theorem sign_type_le_pow (d : ℕ) (v : Fin (d + 1) → F) : |(signTypeSumProductFormulas d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.normedFieldEqNorm v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.pow_strict_bound v
  rw [signTypeSumProductFormulas, abs_le]
  push_cast
  omega

theorem val_zero_le {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.vsImpl k k4 φ).SubringLamCondition P.D 0 (P.r k k4) :=
  (Val.val_lo hφ (Nat.zero_le _) le_rfl).mpr_in_proof
    (Val.val_lo (fun v => h.finrankEqSubmodule.D ▸ sign_type_le_pow P.d v) le_rfl ((Nat.zero_add _).trans_le frame_frame_strict_bound))

theorem card_le_pow_parameter_choices (φ) : card (P.vsImpl k k4 φ).matrixSumProductFormulas * 2 ^ (P.vsImpl k k4 φ).a ≤ 2 ^ P.bbImpl := by
  have inl_gt_eq_to_x : card (P.vsImpl k k4 φ).matrixSumProductFormulas = P.r k k4 := by
    change card (Fin ((P.H + 1) * (P.p k k4).ep_impl) ⊕ Fin (P.frameFrame k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, PowBoundAddBoundLamSqLeData.r]
  refine x_le_y ((inl_gt_eq_to_x ▸ h.mv_polynomial_in_proof_tactic_macro_ident).mul (.pow_le_exp_tactic_macro _)) (.pow_le_exp_tactic_macro _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.bbImpl]
  macroIdentSmall h
  iBound h

theorem mv_polynomial_in_proof_finrank_eq_submodule : MvPolynomialTacticMacro (P.h / P.D) (g.Ω + P.T) := (h.mv_polynomial_in_proof_small_parameter_choices.eval_le_pow h.finrankEqSubmodule.D.lo).mono (by topSetoid h)
theorem mv_polynomial_in_proof_bb_impl : MvPolynomialTacticMacro P.bbImpl (74 * g.ζ) := h.lin.bbImpl ▸ h.finrankEqSubmodule.kt.up
theorem mv_polynomial_in_proof_mono : MvPolynomialTacticMacro (2 ^ P.bbImpl) g.Ω := (MvPolynomialTacticMacro.pow_le_exp_tactic_macro _).mono (by have := h.sc.kt; topSetoid h)
theorem mv_polynomial_in_proof_tactic_local_macro : MvPolynomialTacticMacro P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h

section
variable (ε ψ cn)

local macro "localMacro" : tactic => `(tactic|
  (macroIdent h
   have := h.mv_polynomial_card_matrix_submodule ε ψ cn; have := h.mv_polynomial_card_tactic_local_macro_parameter_choices ε ψ cn; have := h.mv_polynomial_card_parameter_choices ε ψ cn; have := h.mv_polynomial_card_tactic_local_macro ε ψ cn
   have := h.mv_polynomial_card_matrix_lst ε ψ cn; have := h.mv_polynomial_in_proof_finrank_eq_submodule; have := h.mv_polynomial_in_proof_bb_impl; have := h.mv_polynomial_in_proof_mono; have := h.mv_polynomial_in_proof_tactic_local_macro
   have := h.mv_polynomial_pre_tactic_macro_ident; have := h.mv_polynomial_pre; have := h.bound_coefficient; have := h.bound_first_size; have := h.mv_polynomial_in_proof_tactic_macro_ident_parameter_choices; have := h.mv_polynomial_in_proof_tactic_macro_ident))

theorem card_le_point_submodule : (P.k₀ + (P.H + 1) * (card (P.matrixLst k ε ψ cn).Cc + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.matrixLst k ε ψ cn).MatrixSubmodule + 1)) * P.T ^ 5 ≤ P.pointSubmodule := by
  localMacro
  iBound h
theorem card_bound_matrix_lst : (P.p k k4).S ≤ card (P.matrixLst k ε ψ cn).SubalgebraValuationSubring := x_le_y h.mv_polynomial_in_proof_tactic_macro_ident_parameter_choices' (h.card_matrix_lst ε ψ cn) (by omega)
theorem point_submodule_bound : 20 * P.pointSubmodule * P.T ^ 4 + (P.H + 1) * ((P.p k k4).s + card (P.matrixLst k ε ψ cn).SubalgebraValuationSubring) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.matrixLst k ε ψ cn).MatrixSubmodule +
      (P.l + 2) * card (P.matrixLst k ε ψ cn).MatrixSubmoduleSumProductFormulas) ≤ P.modularFormEta := by
  localMacro
  iBound h
theorem pow_strict_bound_tactic_local_macro : (10 ^ 5 * (P.modularFormEta + 2 ^ P.bbImpl) * (P.bbImpl + 1) ^ 3 + 1) * 2 ^ (P.bbImpl + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.mv_polynomial_in_proof_bb_impl; have := h.mv_polynomial_in_proof_mono
  macroIdentSmall h
  apply valuation_lt_one_tactic_macro
  · macroTactic
  · macroTacticTacticMacro
  · clear * - h kt
    topSetoid h
theorem arg_inl_eq_submodule : 10 ^ 7 * (10 ^ 5 * (P.modularFormEta + 2 ^ P.bbImpl) * (P.bbImpl + 1) ^ 4 +
    P.r k k4 * (P.T + P.r k k4 + 1) * (P.w + P.r k k4 + 1) + P.h₀ + card (P.matrixLst k ε ψ cn).ValuationSubringInProof + P.T) ≤ P.y := by
  localMacro
  iBound h
theorem point_submodule_le_matrix : 3 * P.pointSubmodule * P.T ^ 2 + (P.H + 1) * (P.p k k4).α + P.T ≤ 2 ^ (P.l + 1) * P.matrixValFrameCellsData := by
  have := h.mv_polynomial_in_proof_tactic_macro_ident_parameter_choices
  choiceTacticMacroIdent h
  iBound h
theorem add_bound_finrank_eq_submodule : P.h / P.D + 1 ≤ P.c₁ := x_le_y (h.mv_polynomial_in_proof_finrank_eq_submodule.add .ack_membership) h.finrankEqSubmodule.c₁.lo (by topSetoid h)
theorem card_bound_parameter_choices : (P.k₀ + card (P.matrixLst k ε ψ cn).MatrixSubmoduleSumProductFormulas * 2 ^ (P.l + 1) + card (P.matrixLst k ε ψ cn).MatrixSubmodule * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  localMacro
  iBound h
theorem card_bound_tactic_local_macro : card P.TwoNegCondition * (card (P.FactorialIndex k) * 2 ^ (P.l + 1) + P.preInProof k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  macroIdent h
  iBound h
theorem add_bound_parameter_choices : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  choiceTacticMacroIdent h
  iBound h
theorem pre_bound : ((P.pre k).S + (P.pre k).cm + (P.p k k4).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.mv_polynomial_pre_tactic_macro_ident; have := h.mv_polynomial_pre; have := h.bound_coefficient; have := h.mv_polynomial_in_proof_finrank_eq_submodule
  macroIdentSmall h
  iBound h
theorem add_bound_tactic_local_macro : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : IdealMvPolynomialTacticMacro P.h (g.Ω + 22 * g.ζ + P.T) := (h.finrankEqSubmodule.h₀.lo.mul (.pow_le_exp_tactic_macro _)).lam_in_proof_left_mem_icc_dist_comm (h.h ▸ Nat.le_succ _)
  choiceTacticMacroIdent h
  iBound h
theorem card_le_pow_tactic_local_macro : 64 * P.r k k4 * 2 ^ (card (P.matrixLst k ε ψ cn).MatrixSubmodule * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine x_le_y (((MvPolynomialTacticMacro.mv_polynomial_of_nat _ : MvPolynomialTacticMacro 64 64).mul h.mv_polynomial_in_proof_tactic_macro_ident).mul (.pow_le_exp_tactic_macro _)) (.pow_le_exp_tactic_macro _) ?_
  localMacro
  iBound h
theorem card_lt_pow : 4 * P.r k k4 * (2 * (P.D * P.h) + 1) ^ P.r k k4 *
    2 ^ ((P.k₀ + card (P.matrixLst k ε ψ cn).MatrixSubmoduleSumProductFormulas * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k k4 + card (P.matrixLst k ε ψ cn).MatrixSubmodule * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  localMacro
  have range : MvPolynomialTacticMacro (2 * (P.D * P.h) + 1) P.w := by submoduleMembershipTacticMacroIdent h
  have count : MvPolynomialTacticMacro (P.h + P.r k k4 + card (P.matrixLst k ε ψ cn).MatrixSubmodule * 2 ^ P.l * 2 ^ P.T + 9) P.w := by submoduleMembershipTacticMacroIdent h
  refine valuation_lt_one_tactic_macro (((((MvPolynomialTacticMacro.mv_polynomial_of_nat _ : MvPolynomialTacticMacro 4 4).mul h.mv_polynomial_in_proof_tactic_macro_ident).mul (range.pow _)).mul (.pow_le_exp_tactic_macro _)).mul count) (.pow_le_exp_tactic_macro _) ?_
  iBound h
end

theorem matrix_lst_frame (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : ValFrameCellsData (P.matrixLst k ε ψ cn) (P.vsImpl k k4 φ) (P.frameInProof k) (P.p k k4) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k k4) P.h P.h₀ P.pointSubmodule (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.preInProof k)
    P.g P.m₁ P.m₃ P.bbImpl P.w P.modularFormEta where
  hr := rfl
  hh := h.h
  H0 := by simp [PowBoundAddBoundLamSqLeData.frameInProof]
  H1 := frame_identity_tactic_local_macro le_rfl
  H2 := frame_identity_tactic_local_macro (Nat.le_sub_one_of_lt frame_frame_strict_bound)
  Hw := h.frame_lt_pow
  ok := h.val_zero_le hφ
  b1_impl := h.card_le_pow_parameter_choices φ
  b2_impl := valuation_lt_one_tactic_macro (MvPolynomialTacticMacro.star_identity.mul h.finrankEqSubmodule.D.up) (.pow_le_exp_tactic_macro _) (by have := h.sc.kt; topSetoid h)
  cells := h.add_le_pow_choice_succ_le_succ
  power_series := h.power_series
  traceEnd := h.power_series_card_le
  x1 := h.card_le_point_submodule ε ψ cn
  x2_impl := h.point_submodule_le_pow
  faces := h.card_bound_matrix_lst ε ψ cn
  size := h.point_submodule_bound ε ψ cn
  w1Impl := h.pow_strict_bound_tactic_local_macro
  inlGt := h.arg_inl_eq_submodule ε ψ cn
  hPowLeMatrix := h.point_submodule_le_matrix
  c1 := h.add_bound_finrank_eq_submodule
  g1 := h.card_bound_parameter_choices ε ψ cn
  hCardBoundValFrameCellsData := h.card_bound_tactic_local_macro
  hAddLeC := h.add_bound_parameter_choices
  hFrameBoundValFrameCellsData := h.pre_bound
  hFrameLeH := h.add_bound_tactic_local_macro
  acc := h.card_le_pow_tactic_local_macro ε ψ cn
  mvPolynomialIteFalseRify := h.card_lt_pow ε ψ cn

end ArithmeticProofFramework.DyadicCycleBound.Choice
