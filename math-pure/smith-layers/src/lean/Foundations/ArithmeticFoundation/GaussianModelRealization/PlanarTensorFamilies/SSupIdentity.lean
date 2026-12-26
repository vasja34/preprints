-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Rational
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SSupBound
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SupremumOnFiniteSets
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Slice

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open SumFiberwiseProdNeZeroIffTheory
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section getDNone
variable (F : TensorValuation P)

theorem s_sup_identity_s_sup_identity_planar_tensor_families {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (polynomialGNonneg F y).sSupGNonnegSSup (tensorKroneckerProduct S T) (fun v a => ws v a.1 + wt v a.2) =
      (polynomialGNonneg F y).sSupGNonnegSSup S ws + (polynomialGNonneg F y).sSupGNonnegSSup T wt :=
  le_antisymm ((polynomialGNonneg F y).s_sup_bound_polynomial_g_nonneg hS hT ws wt) (s_sup_bound_planar_tensor_families F y hS hT ws wt)

theorem s_sup_bound_s_sup_bound_polynomial {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : PolynomialCoeffCondition A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (polynomialGNonneg F y).sSupGNonnegSSup S ws ≤ (polynomialGNonneg F y).sSupGNonnegSSup T wt := SumFiberwiseProdNeZeroIffTheory.s_sup_bound_s_sup_bound_polynomial F y A e h h0 hw

theorem log_le_s_sup {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((polynomialGNonneg F y).sSupGNonnegSSup (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (polynomialGNonneg F y).sSupGNonnegSSup (rationalPlanarTensorFamilies S m₀ T) wt := SumFiberwiseProdNeZeroIffTheory.log_le_s_sup F y hT hg wt

theorem s_sup_identity_decidable_eq {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (polynomialGNonneg F y).sSupGNonnegSSup (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (polynomialGNonneg F (y ∘ h)).sSupGNonnegSSup T wt :=
  le_antisymm (s_sup_bound_s_sup_bound_planar_tensor_families' F h h0 y wt) (s_sup_bound_s_sup_bound_planar_tensor_families F h h0 y wt)

theorem update_le_s_sup {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (polynomialGNonneg F (Function.update y v q)).sSupGNonnegSSup T wt ≤
      (polynomialGNonneg F y).sSupGNonnegSSup T wt + Real.log A.card * F.d (y v) q := by
  refine GNonnegMonoGNonnegData.s_sup_le_b _ h0 wt fun n τ hτ => ?_
  have h1 := (polynomialGNonneg F y).add_le_s_sup (fun _ a => a) wt T n τ hτ
  have h2 := F.move (zMemRange (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((value_ne_zero_aeval_eq_range hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [polynomial_g_nonneg_eq_polynomial] at h1 ⊢
  linarith

theorem s_sup_bound_supremum_on_finite_sets {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (polynomialGNonneg F y).sSupGNonnegSSup (rationalInProof S q c T) (fun v a => wt v a.1) ≤ (polynomialGNonneg F y).sSupGNonnegSSup T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  SumFiberwiseProdNeZeroIffTheory.s_sup_bound_supremum_on_finite_sets F h0 y wt hS hc q

end getDNone

section flat
variable (F : Flat)

theorem s_sup_gt {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → EuclideanPlane) × (∀ v, X v → ℝ) => (polynomialGNonneg F.toTensorValuation p.1).sSupGNonnegSSup T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => GNonnegMonoGNonnegData.s_sup_le_b _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((polynomialGNonneg F.toTensorValuation p.1).add_le_s_sup (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((polynomialGNonneg F.toTensorValuation q.1).add_le_s_sup (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.polynomial_gt (zMemRange (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : gNonneg (a • p + b • q).2 τ = a * gNonneg p.2 τ + b * gNonneg q.2 τ := by
    simp [gNonneg, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [polynomial_g_nonneg_eq_polynomial, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem s_sup_identity_congr_arg {T : (∀ v, X v) → ℚ} (y : V → EuclideanPlane) (wt : ∀ v, X v → ℝ) (c : EuclideanPlane) :
    (polynomialGNonneg F.toTensorValuation fun v => y v + c).sSupGNonnegSSup T wt = (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (labelledTensor R fun v => y v + c) = F.val (labelledTensor R y) :=
    F.eval_identity_flat_hg (labelledTensor R y) c
  simp only [GNonnegMonoGNonnegData.sSupGNonnegSSup, polynomial_g_nonneg_eq_polynomial, h]

theorem s_sup_identity_planar_tensor_families (hF : F.IsPositivelyHomogeneous) {T : (∀ v, X v) → ℚ} (y : V → EuclideanPlane) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (polynomialGNonneg F.toTensorValuation fun v => t • y v).sSupGNonnegSSup T (fun v a => t * wt v a) = t * (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (labelledTensor R fun v => t • y v) + gNonneg (fun v a => t * wt v a) τ) / n =
        t * ((F.val (labelledTensor R y) + gNonneg wt τ) / n) := by
    have h1 : F.val (labelledTensor R fun v => t • y v) = t * F.val (labelledTensor R y) := hF (labelledTensor R y) t ht
    have h2 : gNonneg (fun v a => t * wt v a) τ = t * gNonneg wt τ := by simp only [gNonneg, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [GNonnegMonoGNonnegData.sSupGNonnegSSup, polynomial_g_nonneg_eq_polynomial, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end ArithmeticProofFramework.FlatRealization
