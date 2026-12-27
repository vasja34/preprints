-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.TacticIdent

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : MvPolynomialTacticMacro x g.ν := h.finrankEqSubmodule.μ.lam_in_proof_left_mem_icc_dist_comm hx

structure MatrixDerivationCondition (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData) (g : TacticDataInProof) : Prop where
  a : MvPolynomialTacticMacro k.a g.ν
  e : MvPolynomialTacticMacro k.e g.ν
  K : MvPolynomialTacticMacro k.K g.ν
  n₀ : MvPolynomialTacticMacro k.n₀ g.ν
  cp : MvPolynomialTacticMacro k.cp g.ν
  x : MvPolynomialTacticMacro k4.x g.ν
  C : MvPolynomialTacticMacro k4.C g.ν
  C₂ : MvPolynomialTacticMacro k4.C₂ g.ν
  C₃ : MvPolynomialTacticMacro k4.C₃ g.ν
  n₄ : MvPolynomialTacticMacro k4.n₀ g.ν
  β : MvPolynomialTacticMacro k4.β g.ν
  mvPolynomialSmall : MvPolynomialTacticMacro k4.K g.ν
  ζ : MvPolynomialTacticMacro g.ζ g.ν
  τ : MvPolynomialTacticMacro g.τ g.ν
  I₁ : MvPolynomialTacticMacro P.I₁ g.ν
  I₂ : MvPolynomialTacticMacro P.I₂ g.ν
  l : MvPolynomialTacticMacro P.l g.ν
  l₂ : MvPolynomialTacticMacro P.l₂ g.ν
  mvPolynomialMatrixIdentity : MvPolynomialTacticMacro P.mvPolynomialMatrixIdentity g.ν
  q₁ : MvPolynomialTacticMacro P.q₁ g.ν
  d : MvPolynomialTacticMacro P.d g.ν
  Λ : MvPolynomialTacticMacro P.Λ g.ν

theorem small_in_proof_small : MatrixDerivationCondition k k4 P g := by
  have := h.sc.valueEqZeroSmall
  constructor <;> exact h.small (by topSetoid h)

macro "macroIdentSmall " h:ident : tactic => `(tactic| (cases Choice.finrankEqSubmodule $h; cases Choice.small_in_proof_small $h))

theorem mv_polynomial_lam_small : IdealMvPolynomialTacticMacro k.K 0 := h.K
theorem mv_polynomial_in_proof_small : MvPolynomialTacticMacro P.T (g.τ + 16) := by
  refine MvPolynomialTacticMacro.lam_in_proof_left_mem_icc_dist_comm (y := 16 * P.kkImpl) ?_ (by topSetoid h)
  macroIdentSmall h
  submoduleMembershipTacticMacroIdent h
theorem lam_mv_polynomial : IdealMvPolynomialTacticMacro P.T g.τ := by
  exact h.finrankEqSubmodule.kkImpl.lo.lam_in_proof_left_mem_icc_dist_comm (by topSetoid h)
theorem mv_polynomial_in_proof_omega : MvPolynomialTacticMacro (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.mv_polynomial_in_proof_small
  macroIdentSmall h
  submoduleMembershipTacticMacroIdent h
theorem log_bound_small : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.mv_polynomial_in_proof_small.log_bound_tactic_macro
  topSetoid h
theorem mv_polynomial_log_small : MvPolynomialTacticMacro (Nat.log 2 P.T + 2) g.ν := h.small h.log_bound_small
theorem mv_polynomial_subring_small : MvPolynomialTacticMacro P.subringInProof g.ν := h.mv_polynomial_log_small.lam_in_proof_left_mem_icc_dist_comm (Nat.le_succ _)
theorem mv_polynomial_in_proof_small_finrank_eq_submodule : MvPolynomialTacticMacro P.H P.b := h.finrankEqSubmodule.H.up.lam_in_proof_left_mem_icc_dist_comm (Nat.le_succ _)
theorem mv_polynomial_in_proof_small_parameter_choices : MvPolynomialTacticMacro P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  macroIdentSmall h
  rw [h.h]
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_small_parameter_choices' : MvPolynomialTacticMacro (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  macroIdentSmall h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_h_add_identity : MvPolynomialTacticMacro P.hAddIdentity g.α₀ := by
  have := h.mv_polynomial_in_proof_small_parameter_choices'
  rw [h.lin.hAddIdentity]
  macroIdentSmall h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_in_proof_top_setoid : MvPolynomialTacticMacro (logLeNatAbs (2 ^ (P.l + 1))) (3 * g.ν) := (MvPolynomialTacticMacro.pow_le_exp_tactic_macro _).log_le_nat_abs (h.small (by topSetoid h))
theorem mv_polynomial_in_proof_log_le_nat_abs : MvPolynomialTacticMacro (logLeNatAbs (2 ^ P.l₂)) (3 * g.ν) := (MvPolynomialTacticMacro.pow_le_exp_tactic_macro _).log_le_nat_abs (h.small (by topSetoid h))

macro "choiceTacticMacroIdent " h:ident : tactic => `(tactic|
  (macroIdentSmall $h
   have := Choice.mv_polynomial_lam_small $h; have := Choice.mv_polynomial_in_proof_small $h; have := Choice.lam_mv_polynomial $h; have := Choice.mv_polynomial_log_small $h
   have := Choice.mv_polynomial_subring_small $h; have := Choice.mv_polynomial_in_proof_small_finrank_eq_submodule $h; have := Choice.mv_polynomial_in_proof_small_parameter_choices $h; have := Choice.mv_polynomial_in_proof_small_parameter_choices' $h
   have := Choice.mv_polynomial_in_proof_h_add_identity $h; have := Choice.mv_polynomial_in_proof_top_setoid $h; have := Choice.mv_polynomial_in_proof_log_le_nat_abs $h))

omit h in
theorem card_eq_pow_small (n : ℕ) : card (BinaryVector n) = 2 ^ n := by simp

theorem mv_polynomial_card_small_card : MvPolynomialTacticMacro (card (P.FactorialIndex k)) (g.A₁ + 3 * g.ν) := by
  rw [card_eq_pow_args_ops le_rfl]
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_card_card : MvPolynomialTacticMacro (card (P.LstMvPolynomial k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine MvPolynomialTacticMacro.lam_in_proof_left_mem_icc_dist_comm ?_ (card_le_card_factorial le_rfl)
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem mv_polynomial_card_small : MvPolynomialTacticMacro (card (P.LstLst k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.mv_polynomial_card_small_card
  have := h.mv_polynomial_card_card
  rw [Fintype.card_sum, Fintype.card_prod (P.FactorialIndex k), card_eq_pow_small]
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
omit h in
theorem card_in_proof_parameter_choices : IdealMvPolynomialTacticMacro (card (P.LstLst k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.FactorialIndex k), card_eq_pow_small, card_eq_pow_args_ops le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem mv_polynomial_card_small_parameter_choices : MvPolynomialTacticMacro (card (P.LstPreLam k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (LstCardFactorial _ _), card_eq_pow_small, card_eq_pow_args_ops le_rfl]
  refine MvPolynomialTacticMacro.lam_in_proof_left_mem_icc_dist_comm ?_ (Nat.add_le_add_right (card_le_card_factorial le_rfl) _)
  choiceTacticMacroIdent h
  submoduleMembershipTacticMacroIdent h
theorem card_in_proof_small : LogConditionTacticMacro (card P.TwoNegCondition) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, card_eq_pow_small, Fintype.card_fin, h.finrankEqSubmodule.W₀, ← pow_add, add_assoc]
  rfl

end ArithmeticProofFramework.DyadicCycleBound.Choice
