-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable

@[expose] public section

open Finset

namespace ArithmeticProofFramework.DyadicCycleBound

abbrev NumberFieldLamCondition := ZMod 2

def MvPolynomialHouseExpHouseData {X : Type} (a : X → ℤ) (ValuationCondition : (X → ℤ) → Prop) (J lo hi acc z : ℕ) : Prop :=
  ∃ (t : Fin J → X → ℤ) (h : Fin J → ℤ) (E Z : X → ℤ), (∀ j, ValuationCondition (t j) ∧ -(lo : ℤ) ≤ h j ∧ h j < hi) ∧
    ∀ x, (a x : ℚ) = ∑ j, (2 : ℚ) ^ h j * t j x + E x / (2 : ℚ) ^ lo + (2 : ℚ) ^ hi * Z x ∧
      |(E x : ℚ) / (2 : ℚ) ^ lo| ≤ 1 / 2 ^ acc ∧ |Z x| ≤ 2 ^ z

def SignTypeCondition {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] {weierstrassCurveSubmodule : V → Type}
    (en : P → Bool → V) (ld : P → ℕ) (t : (∀ v, weierstrassCurveSubmodule v) → ℤ) : Prop :=
  ∃ A : ∀ v, weierstrassCurveSubmodule v → ((p : P) → Fin (2 ^ ld p)) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : (p : P) → Fin (2 ^ ld p), ∏ v, (A v (x v) y : ℤ)

def resultantIffRoots : Fin 4 → Bool → Fin 4 :=
  ![fun b => cond b 1 0, fun b => cond b 3 2, fun b => cond b 3 0, fun b => cond b 2 1]

def PermConditionSubmoduleSpanCondition : Prop :=
  ∀ ρ : ℕ, 0 < ρ → ∃ n₀ β : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
    MvPolynomialHouseExpHouseData (oppositePairIndicator n) (fun t => ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p] t)
      (2 ^ (n / ρ)) ((C + β) * n) (C' * n) (C * n) (β * n)

def SubmoduleSpanConditionDyadicCycleApproximation : Prop :=
  ∃ K : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (D : ℕ) (g : Fin D → Fin k → NumberFieldLamCondition) (β ld : ℕ), 0 < D ∧ D ^ ν ≤ 2 ^ k ∧ D ≤ β ∧
    Submodule.span NumberFieldLamCondition (Set.range g) = ⊤ ∧ ld * D ≤ K * β ∧
    ∃ n₀ b : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∀ π : Equiv.Perm (Fin k → NumberFieldLamCondition),
      MvPolynomialHouseExpHouseData (X := (Fin k → NumberFieldLamCondition) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (SignTypeCondition (P := (Fin k → NumberFieldLamCondition) × Fin D) (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
        ((C + C' + b) * n) ((C + b) * n) (C' * n) (C * n) (b * n)

end ArithmeticProofFramework.DyadicCycleBound
