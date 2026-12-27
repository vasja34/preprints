-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.FillSignType

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace IntegralAccTheory

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem cast_prod_abs_prod {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ) (z : ∀ v, Fin n → X v) :
    |(tensorPower n x z : ℝ)| ≤ M ^ n := by
  rw [tensorPower, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exp_nonneg_acc_card (x : (∀ v, X v) → ℚ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  have := single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|)]

omit [DecidableEq V] in
theorem card_le_exp_acc_card {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  refine le_trans ?_ (Real.exp_le_exp.2 hX)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => Real.le_exp_log _

theorem exp_bound_acc_card {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, mul_comm _ (l : ℝ), Real.exp_nat_mul, two_mul, Real.exp_add]
  gcongr
  exacts [card_le_exp_acc_card hX, card_le_exp_acc_card hY]

omit [DecidableEq V] in
theorem mul_bound_in_proof_acc_card {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hN l.cast_nonneg

end IntegralAccTheory

namespace TensorValuation.CondSuccCondition

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem of_isomorphic_equiv_of_isomorphic {l : ℕ} (H : F.CondSuccCondition (tensorPower l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.CondSuccCondition (tensorPower l (ArithmeticProofFramework.tensorKroneckerProduct x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (labelledTensor b y)) := by
  rw [← F.pow]
  exact (H.kronecker_map_eq_trace (hb.finrank_eq_submodule l) (IntegralAccTheory.cast_prod_abs_prod hβ l)).intermediate_field_gt (fun _ w => (fun i => (w i).1, fun i => (w i).2))
    fun _ => prod_mul_distrib

theorem mv_polynomial_identity_sign_type_acc {m r l ϱ : ℕ} (H : F.CondSuccCondition (tensorPower m x) y θ δ h s) (hx : Integral x) {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) : F.CondSuccCondition (tensorPower l (tensorPower ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (labelledTensor x y)) := by
  let e : Fin m ⊕ Fin r ≃ Fin l × Fin ϱ := Fintype.equivOfCardEq (by simpa using hm)
  rw [← F.pow]
  refine (H.kronecker_map_eq_trace (hx.finrank_eq_submodule r) (IntegralAccTheory.cast_prod_abs_prod hM r)).intermediate_field_gt
    (fun _ w => (fun i => w (e (.inl i)).1 (e (.inl i)).2, fun i => w (e (.inr i)).1 (e (.inr i)).2)) fun z => ?_
  simp only [tensorPower, ArithmeticProofFramework.tensorKroneckerProduct]
  rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]

theorem acc_card_liouville_flats {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : SignTypeCardCondition θ acc J S x)
    (H : ∀ θ', F.CondSuccCondition x y θ' δ h s) : F.CondSuccCondition S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, hA⟩ := hS
  simpa only [Fintype.card_fin] using mpr_in_proof (fun j => (H (2 ^ k j)⁻¹).card_labelled_tensor (A j)) (H 0).value_nonneg_labelled_tensor (Z₀ := Z)
    fun z => by simpa only [div_eq_inv_mul] using hA z

end TensorValuation.CondSuccCondition

end ArithmeticProofFramework
