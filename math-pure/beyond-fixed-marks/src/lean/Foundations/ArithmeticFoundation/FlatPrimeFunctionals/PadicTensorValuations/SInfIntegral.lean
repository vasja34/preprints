-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.PolynomialGNonneg

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def PadicNormCondition (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop := ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def sInfLog (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, t j ≠ 0 ∧ PadicNormCondition ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (labelledTensor (t j) y) - m j) / G))}

def rankClosure (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = sInfLog F ℓ G (tensorPower n T) y / n}

structure SInfData (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def SInfData.evalEqSum (z : SInfData V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  integralInProof (X := fun i _ => Fin (z.n i + 1)) fun i => equalityTensor (z.S i)

def sInfPolynomial (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : SInfData V, r = rankClosure F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y)}

def LamInProof (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop := ∀ z : SInfData V, F.val (labelledTensor z.evalEqSum y) ≤ rankClosure F ℓ G z.evalEqSum y

theorem SInfData.value_ne_zero_s_inf_integral (z : SInfData V) : z.evalEqSum ≠ 0 := integral_ne_zero fun _ => ne_iff_arbitrary _
theorem SInfData.valuation_le_mul (z : SInfData V) : Integral z.evalEqSum := Integral.integral_in_proof fun _ => integral_in_proof_of_isomorphic _

end ArithmeticProofFramework.FlatRealization
