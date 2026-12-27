-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.PreLam
public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.TacticMacro

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open LogImpl

structure TacticDataInProof where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ wbImpl w₃ s₁ s₂ : ℕ)

structure ProjectiveVarietiesConditionTacticIdent (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData) (g : TacticDataInProof) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + k4.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.wbImpl + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.wbImpl + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  mvPolynomialMatrixIdentity : P.mvPolynomialMatrixIdentity = g.ζ
  hAddIdentity : P.hAddIdentity = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  bbImpl : P.bbImpl = P.kt

structure OrderTacticData (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData) (g : TacticDataInProof) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.kkImpl
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.kkImpl
  valueEqZeroSmall : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + k4.x + k4.C + k4.C₂ + k4.C₃ + k4.n₀ + k4.β + k4.K +
    k4.C₃ * (2 * g.τ) ≤ g.μ
  ζ : k4.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ k4.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.kkImpl = g.Ω + 4 * g.ζ

structure SubmoduleTacticIdent (P : PowBoundAddBoundLamSqLeData) (g : TacticDataInProof) : Prop where
  μ : MvPolynomialTacticMacro g.μ g.ν
  z : LogConditionTacticMacro P.z g.ζ
  lam : LogConditionTacticMacro P.lam g.ζ
  kkImpl : LogConditionTacticMacro P.kkImpl g.τ
  H : LogConditionTacticMacro (P.H + 1) P.b
  π : LogConditionTacticMacro P.π g.p
  q : LogConditionTacticMacro P.q (22 * g.ζ)
  ratFuncSubmodule : LogConditionTacticMacro P.ratFuncSubmodule g.R
  SubmoduleMatrixCondition : LogConditionTacticMacro P.SubmoduleMatrixCondition g.R
  matrixValFrameCellsData : LogConditionTacticMacro P.matrixValFrameCellsData g.R
  pointSubmodule : LogConditionTacticMacro P.pointSubmodule (g.p + 1032 * g.τ)
  y : LogConditionTacticMacro P.y (g.Γ + g.Ω)
  γ₁ : LogConditionTacticMacro P.γ₁ g.Γ
  k₀ : LogConditionTacticMacro P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : LogConditionTacticMacro P.σ₁ g.s₁
  Co : LogConditionTacticMacro P.Co (2 * g.A₁ + 2 * g.ζ)
  MatrixSubmoduleMvPolynomialCondition : LogConditionTacticMacro P.MatrixSubmoduleMvPolynomialCondition (4 * g.A₁ + 3 * g.ζ)
  no : LogConditionTacticMacro P.no (12 * g.A₁ + 10 * g.ζ)
  logConditionParameterChoices : LogConditionTacticMacro P.logConditionParameterChoices (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : LogConditionTacticMacro P.γ₂ P.I₂
  W₀ : LogConditionTacticMacro P.W₀ g.w₀
  submoduleMatrixIdentity : LogConditionTacticMacro P.submoduleMatrixIdentity g.wbImpl
  W₃ : LogConditionTacticMacro P.W₃ g.w₃
  σ₂ : LogConditionTacticMacro P.σ₂ g.s₂
  σ₃ : LogConditionTacticMacro P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  Ci : LogConditionTacticMacro P.Ci (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  logConditionMatrixSubmoduleMvPolynomialCondition : LogConditionTacticMacro P.logConditionMatrixSubmoduleMvPolynomialCondition (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  subringMatrixIdentity : LogConditionTacticMacro P.subringMatrixIdentity (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  logConditionMatrixIdentity : LogConditionTacticMacro P.logConditionMatrixIdentity (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  logConditionLinearIndependentInProof : LogConditionTacticMacro P.logConditionLinearIndependentInProof (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  logConditionKkImpl : LogConditionTacticMacro P.logConditionKkImpl (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : LogConditionTacticMacro P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : LogConditionTacticMacro P.D₁ (25 * (g.A₂ + P.I₂))
  D : LogConditionTacticMacro P.D P.d
  v₀ : LogConditionTacticMacro P.v₀ g.Ω
  v : LogConditionTacticMacro P.v (g.Ω + 5 * g.ζ)
  C₀ : LogConditionTacticMacro P.C₀ (23 * g.ζ)
  C₀' : LogConditionTacticMacro P.C₀' (24 * g.ζ)
  n : LogConditionTacticMacro P.n (73 * g.ζ)
  kt : LogConditionTacticMacro P.kt (74 * g.ζ)
  Δ : LogConditionTacticMacro P.Δ (g.Ω + P.T)
  m₃ : LogConditionTacticMacro P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : LogConditionTacticMacro P.g (g.Ω + P.T + 11 * g.ζ)
  s : LogConditionTacticMacro P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : LogConditionTacticMacro P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : LogConditionTacticMacro P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : LogConditionTacticMacro P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : LogConditionTacticMacro P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : LogConditionTacticMacro P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  modularFormEta : LogConditionTacticMacro P.modularFormEta (g.Ω + 167 * g.ζ)

structure Choice (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData) (g : TacticDataInProof) : Prop where
  lin : ProjectiveVarietiesConditionTacticIdent k k4 P g
  sc : OrderTacticData k k4 P g
  finrankEqSubmodule : SubmoduleTacticIdent P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : PowBoundAddBoundLamSqLeData) (g : TacticDataInProof) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.wbImpl + g.A₂ + P.I₂
  p : g.p = g.wbImpl + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.wbImpl + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.wbImpl + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.wbImpl + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.wbImpl + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.wbImpl + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.wbImpl + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  mvPolynomialMatrixIdentity : P.mvPolynomialMatrixIdentity = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  bbImpl : P.bbImpl = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.kkImpl ∧
    g.wbImpl + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.kkImpl

theorem Choice.flat {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.wbImpl + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.wbImpl + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨one_mem_pow, pow_bound_in_proof, one_bound, mul_bound_in_proof_choice_succ_le_succ, pow_bound_in_proof_matrix_submodule_mv_polynomial_condition, pow_divisibility_choice_succ_le_succ⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.mvPolynomialMatrixIdentity, l.q₁, ?_, l.bbImpl, one_mem_pow, pow_bound_in_proof, I₁ ▸ one_bound, I₂, mul_bound_in_proof_choice_succ_le_succ,
    ?_, l.l ▸ Nat.le_add_right .., pow_bound_in_proof_matrix_submodule_mv_polynomial_condition, by omega, Ω ▸ pow_divisibility_choice_succ_le_succ⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [PowBoundAddBoundLamSqLeData.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, PowBoundAddBoundLamSqLeData.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "topSetoid " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.mvPolynomialMatrixIdentity, fl.q₁, fl.d, fl.bbImpl] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "iBound " h:ident : tactic => `(tactic|
  ((with_reducible first | apply x_le_y | apply valuation_lt_one_tactic_macro); (· macroTactic); (· macroTacticTacticMacro); (· clear * - $h; topSetoid $h)))
macro "submoduleMembershipTacticMacroIdent " h:ident : tactic => `(tactic| (apply MvPolynomialTacticMacro.mono; (· macroTactic); (· clear * - $h; topSetoid $h)))
macro "choiceParameterChoices " h:ident : tactic => `(tactic| (apply IdealMvPolynomialTacticMacro.mono; (· macroTacticTacticMacro); (· clear * - $h; topSetoid $h)))

end ArithmeticProofFramework.DyadicCycleBound
