-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.CardBound
public import ArithmeticFoundation.TensorValuations.LabelledTensors.SignTypeCardConditionTransfer
public import ArithmeticFoundation.TensorValuations.LabelledTensors.QuadraticLeExpOfNonnegExp

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework



variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace AccSumPowTheory

noncomputable def expLeY (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem value_nonneg_approx (T : (∀ v, Y v) → ℚ) : 0 ≤ expLeY T := sum_nonneg fun _ _ => abs_nonneg _

theorem single_le_sum_abs_nonneg_le (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ expLeY T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem pow_identity_approx (n : ℕ) (T : (∀ v, Y v) → ℚ) : expLeY (tensorPower n T) = expLeY T ^ n := by
  rw [expLeY, expLeY, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [tensorPower, abs_prod, Equiv.piComm]

theorem exp_bound_approx (n : ℕ) (T : (∀ v, Y v) → ℚ) : expLeY (tensorPower n T) ≤ Real.exp (expLeY T * n) :=
  (pow_identity_approx n T).trans_le (pow_le_exp_sub_protected (value_nonneg_approx T) n)

theorem card_identity_approx (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def detGtFromBlocks (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem mul_identity_approx (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    tensorPower l (tensorPower m T) z = tensorPower (l * m) T fun v => detGtFromBlocks l m _ (z v) := by
  simp only [tensorPower]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [detGtFromBlocks]

theorem add_eq_mul_approx (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v) (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, tensorPower (l * m + r) S x = tensorPower r S (fun v => g₀ v (x v)) * tensorPower l (tensorPower m S) fun v => g₁ v (x v) := by
  refine ⟨fun v x i => x (Fin.natAdd _ i), fun v x => (detGtFromBlocks l m _).symm fun i => x (Fin.castAdd r i), fun x => ?_⟩
  rw [mul_identity_approx, mul_comm (tensorPower r S _)]
  simp only [Equiv.apply_symm_apply, tensorPower, Fin.prod_univ_add]

theorem equiv_identity_approx (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin n → X v × Y v) :
    tensorPower n (tensorKroneckerProduct S T) z = tensorKroneckerProduct (tensorPower n S) (tensorPower n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [tensorPower, tensorKroneckerProduct, prod_mul_distrib]

theorem univ_mem_univ_approx {A : Type} [DecidableEq A] (n : ℕ) :
    tensorPower n (equalityTensor (A := A) (univ : Finset V)) = equalityTensor (A := Fin n → A) univ := by
  funext z
  simp only [tensorPower, equalityTensor, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end AccSumPowTheory

open AccSumPowTheory

variable {O : MemConstMaxMaxData} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem SignTypeCardCondition.mono {θ acc acc' : ℝ} {J : ℕ} (h : SignTypeCardCondition θ acc J S T) (ha : acc ≤ acc') :
    SignTypeCardCondition θ acc' J S T :=
  let ⟨A, e, W, h⟩ := h
  ⟨A, e, W, fun x => (h x).trans ha⟩

theorem MemExpCondition.algebra_map_identity_approx (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (tensorPower n S) (tensorPower n T)) :
    MemExpCondition O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with existsCongr
  have hLtMinIdentityApprox : 0 < η' := by positivity
  refine ((MemConstMaxMaxData.ChainLiftValidData.mul_gt_quadratic_le_exp_of_nonneg_exp (h η' hLtMinIdentityApprox) one_le_two).dep_gt (O.const_le ((9 + 4 / η' ^ 2) / η'))).mono ?_
  rintro C hC n ⟨⟨shortLogBound, h⟩, hn⟩ θ
  obtain ⟨a, ha, hErrBound⟩ := exp_bound_labelled_tensors hLtMinIdentityApprox hC (by linarith) hn
  obtain ⟨J, hJImpl, hA⟩ := (h θ).card_bound_labelled_tensors (hT.finrank_eq_submodule n) a
  refine ⟨J, hJImpl.trans ?_, hA.mono ?_⟩
  · calc _ ≤ Real.exp (η' * n) * Real.exp (2 * (η' * n)) ^ (Fintype.card V + 1) := by gcongr
      _ = Real.exp (η * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, existsCongr]
        congr 1
        push_cast
        field_simp
        ring
  · have h1 : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (by linarith)
    rw [neg_mul, neg_mul]
    exact (add_le_add le_rfl hErrBound).trans (exp_bound_quadratic_le_exp_of_nonneg_exp (by linarith) le_rfl)

theorem MemExpCondition.dep_gt_const_le (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.ChainLiftValidData fun C n => ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower n S) (tensorPower n T)) : MemExpCondition O S T :=
  MemExpCondition.algebra_map_identity_approx hT fun η hη => ((h η hη).dep_gt (O.const_le (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
    (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (mul_le_exp hη hn.2))

theorem MemExpCondition.approx (h : MemExpCondition O S T) : ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower n S) (tensorPower n T) := by
  refine ⟨expLeY T, value_nonneg_approx T, fun η hη => MemConstMaxMaxData.ChainLiftValidData.mono (h η hη) fun C _ n hn θ => ?_⟩
  obtain ⟨J, hJImpl, hA⟩ := hn θ
  exact (hA.acc_in_proof_right (Real.one_le_exp (mul_nonneg (value_nonneg_approx T) n.cast_nonneg)) (exp_bound_approx n T)).mono le_rfl hJImpl le_rfl

end ArithmeticProofFramework
