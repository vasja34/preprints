-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatIntegralEstimates.TelescopingBounds.FoundationsLemmas

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def CastRingHomCondition (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  PolynomialCoeffCondition (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T

structure GNonnegMonoGNonnegData (V : Type) [Fintype V] [DecidableEq V] where
  val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G : ℝ
  g : Finset V → ℝ
  g_nonneg : ∀ S, 0 ≤ g S
  subalgebraBoundGNonnegSSup : ∀ S, g S ≤ G
  mono : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    MaxCondition S T → S ≠ 0 → val S ≤ val T
  leAntisymmKerEq : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    S ≠ 0 → T ≠ 0 → val (tensorKroneckerProduct S T) ≤ val S + val T
  pow : ∀ {X : V → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (n : ℕ), T ≠ 0 → val (tensorPower n T) = n * val T
  sum_le : ∀ {X : V → Type} {ι : Type} [∀ v, Fintype (X v)] [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ},
    (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 → val (∑ i, T i) ≤ s + G * Real.log (Fintype.card ι)
  valueNonnegPolynomialLe : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, CastRingHomCondition A e S T → S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V),
    T ≠ 0 → val (tensorKroneckerProduct T (equalityTensor (A := M) S)) = val T + g S * Real.log (Fintype.card M)

def zMemRange {Λ : V → Type} (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then tensorPower n T z else 0

def gNonneg {Λ : V → Type} [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) (τ : ∀ v, Λ v → ℕ) : ℝ := ∑ v, ∑ l, β v l * τ v l

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V)

def sSupGNonnegSSup (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ zMemRange (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ) / n}

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization
