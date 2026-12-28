-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.FinrankBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
namespace CompColTheory

def appendEquivInProof {T : ℕ} {Q : Type} [Fintype Q] (S : BinaryVector T × Q → F) (g : BinaryVector T) : ℕ := wt fun q => S (g, q)

lemma sum_identity_sparse_compaction {T : ℕ} {Q : Type} [Fintype Q] (S : BinaryVector T × Q → F) : ∑ g, appendEquivInProof S g = wt S := by
  simp only [appendEquivInProof, wt, card_filter, Fintype.sum_prod_type]

lemma sum_identity_data_at (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : BinaryVector T₁ → BinaryVector T) (ι₂ : BinaryVector T₂ → BinaryVector T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : BinaryVector T → ℕ) (g : BinaryVector T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ : ∃ T₁ T₂, T₁ ≤ T / 2 + 1 ∧ T₂ ≤ T / 2 + 1 ∧ T = T₁ + T₂ :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  refine ⟨T₁, T₂, (Fin.append · 0), Fin.append 0, h₁, h₂, rfl, fun n g => ?_⟩
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Fin.appendEquiv T₁ T₂).trans (Equiv.subLeft g)) _ _ fun p =>
    congrArg n (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [Fin.appendEquiv]

variable [Val]

theorem data_at : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : BinaryVector t → BinaryVector T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (BinaryVector T × Q → F) → Prop) (ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      ValuationConditionInjOnConditionShift (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * appendEquivInProof (existsMatrixFull S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, appendEquivInProof S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, c0, hc⟩ := card_bound
  refine ⟨c, c0, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have add_bound_sum_product_formulas : card (BinaryVector t) = 2 ^ t := by simp
  obtain ⟨P, _, ν, col, hP, mv, logLeFinrank⟩ := hc Q Kv (BinaryVector t) j a k hQ hk (add_bound_sum_product_formulas ▸ ht)
  have cm := mv.shift fun p => ι (col p)
  refine ⟨P, inferInstance, _, _, hP, fun _ _ => trivial, cm, fun S g => ?_⟩
  refine (Nat.mul_le_mul_left _ (shift_le_col col ι (cm.1 S fun _ => trivial) g)).trans ?_
  rw [mul_sum, ← add_bound_sum_product_formulas]
  refine (sum_le_sum fun d _ => logLeFinrank (fun q => S (g - ι d, q)) d).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  rfl

omit [Val] in
lemma pow_bound_in_proof_sparse_compaction {T T₁ T₂ b a a' w : ℕ} {ι₁ : BinaryVector T₁ → BinaryVector T} {ι₂ : BinaryVector T₂ → BinaryVector T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : BinaryVector T → ℕ} (g : BinaryVector T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have e : 2 ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have h : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (5 * a' * 2 ^ T) := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => h₁ (g - ι₂ e)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, smul_eq_mul]
    have : card (BinaryVector T₂) * (2 ^ T₁ * a) ≤ a' * 2 ^ T := by
      rw [e, show card (BinaryVector T₂) = 2 ^ T₂ by simp]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ ha)
    exact Nat.mul_le_mul_left _ (by linarith)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2 ^ T * n₂ g = 2 ^ T₁ * (2 ^ T₂ * n₂ g) := by rw [e, mul_assoc]
    _ ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := Nat.mul_le_mul_left _ h₂
    _ = b * (2 * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + 2 ^ T * (b * a)) := by rw [e]; ring
    _ ≤ b * (2 * (b * (5 * a' * 2 ^ T)) + 2 ^ T * (b * a')) := by gcongr
    _ = _ := by ring

end CompColTheory
end
end ArithmeticProofFramework.DyadicCycleBound
