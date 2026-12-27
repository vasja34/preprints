-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.SignTypeDivLeDivLeft
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.SignType
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ValFrameCellsData
public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.ValFrameCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

structure FrameElimCondition where
  (a e K n₀ cp : ℕ)
structure PreData where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure PowBoundAddBoundLamSqLeData where
  (T' l H π b q ratFuncSubmodule SubmoduleMatrixCondition matrixValFrameCellsData k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co MatrixSubmoduleMvPolynomialCondition no γ₁ mvPolynomialMatrixIdentity σ₁ q₁ I₂ Ci logConditionMatrixSubmoduleMvPolynomialCondition subringMatrixIdentity γ₂ hAddIdentity σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ logConditionParameterChoices logConditionMatrixIdentity logConditionLinearIndependentInProof logConditionKkImpl Λ submoduleMatrixIdentity x₂ d kkImpl W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n pointSubmodule c₁ c c₂ g m₁ m₃ bbImpl w modularFormEta : ℕ)
  valuePosValFrameCellsData : 0 < D

namespace PowBoundAddBoundLamSqLeData
variable (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData)
abbrev T := P.T' + (P.l + 1)
abbrev TwoNegCondition := Fin P.W₀ × BinaryVector (P.T₂ + P.l₂)
abbrev LstMvPolynomial := Lst (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.mvPolynomialMatrixIdentity (P.l + 1) (0 + k.a + 1)
abbrev FactorialIndex := LstCardFactorial (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev LstLst := P.LstMvPolynomial k ⊕ P.FactorialIndex k × BinaryVector (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev LstPreLam := Lst (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.hAddIdentity P.l₂ (P.α k + k.a + 1) ⊕
  LstCardFactorial (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × BinaryVector P.l₂
abbrev matrixLst (ε : BinaryVector P.T' × BinaryVector (P.l + 1) ≃+ BinaryVector P.T)
    (ψ : (BinaryVector P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → BinaryVector P.T × Fin (P.H + 1) × Fin P.π →
      BinaryVector P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.ratFuncSubmodule))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.SubmoduleMatrixCondition × Bool ⊕ Fin P.matrixValFrameCellsData ↪ BinaryVector P.T) : MatrixSubmoduleSrcData :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.ratFuncSubmodule, P.SubmoduleMatrixCondition, P.matrixValFrameCellsData, P.k₀, ε, P.TwoNegCondition, P.LstMvPolynomial k, P.FactorialIndex k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def frameFrame := P.i₁ k + (P.H + 1) * P.k₁ k
def frameInProof : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.logConditionParameterChoices else if j < P.frameFrame k then P.logConditionMatrixIdentity else P.h,
  P.D, P.s, P.Δ, P.valuePosValFrameCellsData⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def preInProof := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def linearIndependentCond := 2 ^ (k.a * P.I₂) * P.n₂ k
def linearIndependentCondPreLam := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * logLeNatAbs (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.hAddIdentity + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def linearIndependentInProof (b : Bool) := cond b P.logConditionKkImpl P.logConditionLinearIndependentInProof
def cardSubmodule := 2 ^ (P.T₂ + P.l₂) * card (P.LstLst k)
def logHeightLeFinrankPreLam (b : Bool) := 2 * P.linearIndependentInProof b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.linearIndependentCond k +
  10 ^ 6 * (P.linearIndependentInProof b * card (P.LstPreLam k) + P.cardSubmodule k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def submoduleMvPolynomial := P.W₀ * P.logConditionLinearIndependentInProof + P.submoduleMatrixIdentity * P.logConditionKkImpl
def mvPolynomialPreLam := card P.TwoNegCondition * card (P.FactorialIndex k) * 2 ^ (P.l + 1)
def p₁ : AddBoxData := ⟨0, 0, P.mvPolynomialPreLam k, 0, P.mvPolynomialPreLam k⟩
def p₂ : AddBoxData := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.logHeightLeFinrankPreLam k false + P.logConditionLinearIndependentInProof * card (P.LstPreLam k) + P.linearIndependentCond k + (k.e * P.I₂ + 1) * P.T) +
    P.submoduleMatrixIdentity * (P.logHeightLeFinrankPreLam k true + P.logConditionKkImpl * card (P.LstPreLam k) + P.linearIndependentCond k + P.cardSubmodule k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.linearIndependentCond k + P.logConditionLinearIndependentInProof * card (P.LstPreLam k) + 3 * P.T) +
    P.submoduleMatrixIdentity * (P.linearIndependentCond k + P.cardSubmodule k + P.logConditionKkImpl * card (P.LstPreLam k) + 3 * P.T)⟩
def p₃ : AddBoxData := ⟨1, P.submoduleMvPolynomial * P.kkImpl, 10 * (P.submoduleMvPolynomial * P.kkImpl + 1), 0, P.submoduleMvPolynomial * P.kkImpl + 1⟩
def pre : AddBoxData := P.p₁ k + (P.p₂ k + P.p₃)
def subringInProof := Nat.log 2 P.T + 1
def submoduleValid (u : ℕ) : AddBoxData := cBoxValuations k4.C₂ k4.K P.subringInProof P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def lamSubmodule := P.linearIndependentCond k + P.cardSubmodule k
def cbImpl : AddBoxData := ⟨P.lam, P.z ^ 2 * P.lam * k4.K * P.v, P.z ^ 2 * P.lam * k4.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def powBoundCastInjective : AddBoxData := P.submoduleValid k4 (2 ^ (P.l + 1)) + (P.submoduleValid k4 (P.lamSubmodule k) + P.cbImpl k4)
def p : AddBoxData := P.powBoundCastInjective k k4 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.frameFrame k + 1 + (P.H + 1) * (P.p k k4).ep_impl
abbrev vsImpl (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.valToXSignType (P.frameFrame k + 1) ((P.H + 1) * (P.p k k4).ep_impl) φ).mprInProof (Val.valToXSignType 0 (P.frameFrame k + 1) (signTypeSumProductFormulas P.d))
end PowBoundAddBoundLamSqLeData

structure IdealIndRenameBindData (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData) : Prop where
  one_mem_pow : 1 ≤ P.I₁
  pow_bound_in_proof : 0 + 3 ≤ 2 ^ P.I₁
  one_bound : 1 ≤ P.Co
  mul_bound_in_proof_choice_succ_le_succ : k.K * P.Co ≤ P.MatrixSubmoduleMvPolynomialCondition
  pow_bound_in_proof_matrix_submodule_mv_polynomial_condition : k.n₀ * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) ^ 3 ≤ P.no
  pow_divisibility_choice_succ_le_succ : P.no ∣ 2 ^ (P.l + 1)
  mul_le_pow_choice_succ_le_succ : k.K * P.no ≤ 2 ^ (P.l + 1)
  add_bound_matrix_submodule_mv_polynomial_condition : k.K * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) * P.no ≤ P.D₁
  one_bound_finrank_eq_submodule : 1 ≤ P.γ₁
  pow_bound_in_proof_choice_succ_le_succ_parameter_choices' : P.γ₁ ≤ 2 ^ P.I₁
  add_lt_mv_polynomial : 6561 + k.a * P.I₁ < 2 ^ P.mvPolynomialMatrixIdentity
  pow_bound_in_proof_choice_succ_le_succ : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  mv_polynomial_bound_choice_succ_le_succ : 6561 + k.a * P.I₁ + P.mvPolynomialMatrixIdentity ≤ P.q₁
  add_bound_choice_succ_le_succ_parameter_choices : 0 + k.a + 1000 ≤ P.q₁
  add_bound_frame_pre : P.l + 1 ≤ P.q₁
  matrix_bound_choice_succ_le_succ : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixValFrameCellsData) ≤ P.y
  pow_bound_in_proof_choice_succ_le_succ_parameter_choices : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  pow_bound_in_proof_exp_le_y : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  pow_bound_in_proof_countable_polynomial : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1))) + 3) + P.s ≤ P.logConditionParameterChoices
  small_in_proof_choice_succ_le_succ : (signTypeSignTypeDivLeDivLeft k.K P.Co P.MatrixSubmoduleMvPolynomialCondition (P.l + 1)).SignIdentityWittVectorCondition P.logConditionParameterChoices (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  matrix_le_card_choice_succ_le_succ : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixValFrameCellsData) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.TwoNegCondition) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  y1_impl : 1 ≤ P.y
  d0_impl : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.logConditionParameterChoices
  HH : P.logConditionParameterChoices ≤ P.logConditionMatrixIdentity
  l1 : 0 < P.q
  l2_impl : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  exp_le_norm : (P.H + 1) * P.π + P.SubmoduleMatrixCondition * 2 + P.matrixValFrameCellsData ≤ 2 ^ P.T
  log_le_mul : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.ratFuncSubmodule
  add_bound_choice_succ_le_succ : P.ratFuncSubmodule ≤ (P.H + 1) * P.π
  add_le_pow_choice_succ_le_succ : P.H + 1 ≤ 2 ^ P.b
  power_series_card_le : P.b ≤ P.T
  power_series : 10 ^ 8 ≤ P.T
  b1_impl : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  b2_impl : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.SubmoduleMatrixCondition * 2 ^ P.T)
  b3_impl : card (P.FactorialIndex k) ≤ 2 ^ P.T
  b4_impl : (P.k₀ + k.e * P.I₁ + P.SubmoduleMatrixCondition + P.matrixValFrameCellsData + (P.H + 1) * (P.π + card P.TwoNegCondition *
      (2 ^ (k.a * P.I₁ + 1) + card (P.LstMvPolynomial k) + card (P.FactorialIndex k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.mvPolynomialMatrixIdentity +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.pointSubmodule
  point_submodule_le_pow : P.pointSubmodule ≤ 2 ^ P.T
  i1_impl : 1 ≤ P.I₂
  i2_impl : P.α k + 3 ≤ 2 ^ P.I₂
  i3_impl : 1 ≤ P.Ci
  i4_impl : k.K * P.Ci ≤ P.logConditionMatrixSubmoduleMvPolynomialCondition
  pow_bound_in_proof_h_add_identity : k.n₀ * (P.Ci + P.logConditionMatrixSubmoduleMvPolynomialCondition) ^ 3 ≤ P.subringMatrixIdentity
  pow_divisibility : P.subringMatrixIdentity ∣ 2 ^ P.l₂
  mul_le_pow_parameter_choices : k.K * P.subringMatrixIdentity ≤ 2 ^ P.l₂
  add_bound_choice_cond_false : k.K * (P.Ci + P.logConditionMatrixSubmoduleMvPolynomialCondition) * P.subringMatrixIdentity ≤ P.D₁
  one_bound_parameter_choices : 1 ≤ P.γ₂
  pow_bound_in_proof_gcongr : P.γ₂ ≤ 2 ^ P.I₂
  pow_strict_bound_choice_cond_false : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.hAddIdentity
  one_bound_choice_cond_false : 1 ≤ P.y₂ k
  card_bound_choice_cond_false : card (P.LstLst k) ≤ P.y₂ k
  pow_bound_in_proof_linear_independent_in_proof : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  pow_bound_in_proof_choice_cond_false : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  pow_bound_in_proof_linear_independent_cond : P.c₂ + P.W₀ * 2 ^ P.T * P.linearIndependentCond k * (4 * (k.K * 2 ^ P.l₂ * logLeNatAbs (2 ^ P.l₂)) + 3) + P.s ≤ P.logConditionMatrixIdentity
  small_in_proof : (signTypeSignTypeDivLeDivLeft k.K P.Ci P.logConditionMatrixSubmoduleMvPolynomialCondition P.l₂).SignIdentityWittVectorCondition P.logConditionMatrixIdentity (P.W₀ * 2 ^ P.T * P.linearIndependentCond k) P.σ₂
  card_le_pow_choice_cond_false : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.LstLst k) * 2 ^ P.T₂)) ≤ P.logConditionLinearIndependentInProof * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  pow_bound_in_proof_mono_submodule_loc_arg_data : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.logConditionKkImpl * 2 ^ (k.a * P.I₂ + 1)
  linear_independent_le_pow : ∀ b, 2 * (P.linearIndependentInProof b * (2 ^ (k.a * P.I₂ + 1) + card (P.LstPreLam k)) + P.cardSubmodule k + 1) ≤ 2 ^ P.Λ
  pow_strict_bound_parameter_choices : P.linearIndependentCond k < 2 ^ P.Λ
  pow_bound_in_proof_of_real_identity : P.q₂ k ≤ 2 ^ P.Λ
  mul_le_submodule : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.submoduleMatrixIdentity * 2 ^ P.T)
  submodule_bound_choice_cond_false : (P.W₀ + P.submoduleMatrixIdentity + 1) * P.T ^ 5 ≤ P.x₂
  pow_bound_in_proof_choice_cond_false_parameter_choices : P.x₂ ≤ 2 ^ P.T
  mul_le_pow_choice_cond_false : P.W₀ * P.linearIndependentCond k ≤ 2 ^ P.T
  mv_polynomial_bound_choice_cond_false : P.c + P.mvPolynomialPreLam k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.linearIndependentCondPreLam k + P.linearIndependentCondPreLam k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.LstPreLam k) + (P.frameFrame k + 1) * (P.d + 1) + 3 ≤ P.kkImpl
  mul_le_pow : 2 * P.submoduleMvPolynomial ≤ P.W₃ * 2 ^ (2 * P.kkImpl)
  valuation_identity_choice_cond_false : P.c + (P.mvPolynomialPreLam k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.submoduleMvPolynomial * P.kkImpl + 1) * 2 ^ P.T + P.s ≤ P.logConditionMatrixIdentity
  x1 : 1 ≤ P.C₀
  x2_impl : 32 * (k4.x + 1 + 1) * (P.C₀ + k4.β) ≤ P.C₀'
  pow_bound_in_proof_choice_lin_parameter_choices : k4.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  pow_bound_in_proof_choice_lin_parameter_choices' : P.Δ ≤ P.v₀ * 2 ^ P.T
  value_pos_choice_lin : 0 < P.n
  pow_bound_add_bound_le : P.n ≤ P.T
  mul_le_pow_mono : 256 * k4.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  pow_bound_in_proof_mono : 512 * k4.C ^ 2 ≤ P.C₀
  pow_bound_in_proof_choice_lin_mono : 256 * k4.C ^ 2 * (k4.x + 2) * (P.C₀ + k4.β) ≤ P.C₀'
  add_bound_choice_lin : (P.C₀ + P.C₀' + k4.β) * P.n ≤ P.D
  pow_bound_in_proof_omega : (P.T + P.T + P.T) ^ k4.C₂ ≤ 2 ^ (P.l + 1)
  card_bound_choice_lin : (card P.TwoNegCondition * card (P.FactorialIndex k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixValFrameCellsData)))) * 2 ^ (P.l + 1) ≤ P.v
  pow_bound_in_proof_choice_lin_parameter_choices'' : 2 ^ (3 * P.T / 4 + k4.C₂) * 2 ^ (P.l + 1) ≤ P.v
  mul_bound_in_proof_parameter_choices : k4.C₂ * P.v₀ ≤ P.v
  mul_le_pow_choice_lin : k4.C₂ * P.v ≤ 2 ^ P.T
  pow_le_lam_submodule : (P.T + P.T + P.T) ^ k4.C₂ ≤ P.lamSubmodule k
  submodule_bound_choice_lin : (P.W₀ + P.submoduleMatrixIdentity) * P.lamSubmodule k ≤ P.v
  lam_submodule_bound : 2 ^ (3 * P.T / 4 + k4.C₂) * P.lamSubmodule k ≤ P.v
  log_lam_le_choice_lin : P.kkImpl ≤ P.T
  pow_bound_in_proof_parameter_choices : P.kkImpl ^ 2 ≤ P.z ^ k4.e'
  log_lam_le : k4.C₃ ≤ P.z
  log_le_lam : (Nat.log 2 P.T + 2) ^ k4.C₃ ≤ P.lam
  log_bound_choice_lin : k4.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  pow_bound_in_proof_kk_impl : P.W₃ * 2 ^ (2 * P.kkImpl) * (P.kkImpl + 1) ≤ P.v
  pow_bound_in_proof_choice_lin : 2 ^ (P.T / 2 + 2 * P.kkImpl + P.kt) * P.T ^ k4.C₃ ≤ P.v
  mul_bound_in_proof_choice_lin : k4.C₃ * P.v₀ ≤ P.v
  lam_le_pow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  top_setoid_le : 2 ≤ P.kkImpl
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → ValFrameCellsData (P.matrixLst k ε ψ cn) (P.vsImpl k k4 φ) (P.frameInProof k) (P.p k k4) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k k4) P.h P.h₀ P.pointSubmodule (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.preInProof k) P.g P.m₁ P.m₃
    P.bbImpl P.w P.modularFormEta

end
end ArithmeticProofFramework.DyadicCycleBound
