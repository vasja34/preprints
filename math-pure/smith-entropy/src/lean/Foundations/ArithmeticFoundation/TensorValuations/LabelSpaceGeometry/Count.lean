-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ProtectedSub

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ProjectiveVarietiesConditionSubIsClosedIInter

open AccSumPowTheory



variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integral_in_proof_count {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    MaxCondition (integralInProof (X := fun _ : κ => X) fun _ => T) (tensorPower (Fintype.card κ) T) :=
  MaxCondition.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm

theorem acc_in_proof (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    MaxCondition (integralInProof fun i => tensorPower (n i) (tensorKroneckerProduct (tensorPower (a i) S) (tensorPower (c i) T)))
      (tensorKroneckerProduct (tensorPower (∑ i, n i * a i) S) (tensorPower (∑ i, n i * c i) T)) := by
  have hcard : ∀ b : ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i * b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine MaxCondition.trans (MaxCondition.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((integral_in_proof_count S).kronecker_map_eq_trace (integral_in_proof_count T))
  simp only [integralInProof, tensorPower, tensorKroneckerProduct, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]

def countImpl {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem count_eq_sum {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) : ∑ i, countImpl ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [countImpl]

theorem count_eq_j {j : ℕ} (ω : Fin j → ι) : ∑ i, countImpl ω i = j := by
  simpa using count_eq_sum ω fun _ => 1

theorem exists_count_integral {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (countImpl ω i) → X v, ∀ x,
      integralInProof (X := fun _ => X) (fun l => B (ω l)) x = integralInProof (fun i => tensorPower (countImpl ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [integralInProof, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]

variable [Nonempty V]

theorem exp_in_proof_count {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    MaxConditionCondition (Real.exp (expLeY T * n)) (tensorPower m T) (tensorPower n T) := by
  refine (MaxConditionCondition.exists_eq_add_of_le_ne_iff hT.1 hT.2 (single_le_sum_abs_nonneg_le T) h).mono ((pow_le_exp_sub_protected (value_nonneg_approx T) _).trans ?_)
  gcongr
  exacts [value_nonneg_approx T, Nat.sub_le _ _]

theorem ProtectedConditionProtectedSub.exp_integral {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), ProtectedConditionProtectedSub (K i * Real.exp (η * n)) (H ^ n) (tensorPower n (B i)) (tensorPower n (tensorKroneckerProduct (tensorPower (a i) S) (tensorPower (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    ProtectedConditionProtectedSub ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (expLeY S * α) * Real.exp (expLeY T * β)))
      (integralInProof (X := fun _ => X) fun l => B (ω l)) (tensorKroneckerProduct (tensorPower α S) (tensorPower β T)) := by
  obtain ⟨g, hg⟩ := exists_count_integral ω B
  rw [← count_eq_sum] at hα hβ
  have key := (((ProtectedConditionProtectedSub.integral_in_proof fun i => h i (countImpl ω i)).le_rfl_protected_sub (acc_in_proof S T _ a c)).le_mul_of_one_le_right_zero_le_one
    ((exp_in_proof_count hS hα).kronecker_map_eq_trace (exp_in_proof_count hT hβ))).intermediate_field_gt g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, count_eq_j] at key

end ArithmeticProofFramework.ProjectiveVarietiesConditionSubIsClosedIInter
