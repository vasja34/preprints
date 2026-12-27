-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.GNonnegSSup

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}



section count
variable {A L : Type} [Fintype A]

open Classical in
def logLeFinrank (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem add_strict_bound_matrix (c : A → L) (a : Fin n → A) (l : L) : logLeFinrank c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem sum_identity_padic_tensor_valuations [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * logLeFinrank c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, logLeFinrank]

theorem key_sum_identity_eq (c : A → L) {a b : Fin n → A} (h : logLeFinrank (fun x => x) a = logLeFinrank (fun x => x) b) :
    logLeFinrank c a = logLeFinrank c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (logLeFinrank c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * logLeFinrank (fun x => x) a x :=
    fun a l => by rw [← sum_identity_padic_tensor_valuations (fun x => x) a fun x => if c x = l then 1 else 0]; simp [logLeFinrank]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem not_forall_prod_eq_zero {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (hR0Impl : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    MaxCondition R T := by
  classical
  refine MaxCondition.intermediate_field_gt (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, hvImpl⟩ := not_forall.1 hp
    rw [hR0Impl x hp, prod_eq_zero (mem_univ v) (by simp [hvImpl]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem ite_eq_left_eq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, logLeFinrank (c v) (z v) = τ v) :
    zMemRange c T n τ z = tensorPower n T z := ite_eq_left fun v l => congrFun (h v) l

theorem value_eq_zero_matrix {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, logLeFinrank (c v) (z v) = τ v) :
    zMemRange c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem fin_prod_fin_equiv_eq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : zMemRange c T n τ z ≠ 0) :
    ∀ v, logLeFinrank (c v) (z v) = τ v := by_contra fun h' => h (value_eq_zero_matrix c T h')

theorem value_ne_zero_matrix {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : zMemRange c T n τ z ≠ 0) : tensorPower n T z ≠ 0 :=
  ite_eq_left_eq c T (fin_prod_fin_equiv_eq h) ▸ h

theorem sum_identity_max_absolute_value [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, logLeFinrank (c v) (z v) = τ v) : gNonneg β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_identity_padic_tensor_valuations, h]

theorem fin_prod_fin_equiv_in_proof_matrix (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : MaxCondition (zMemRange c T n τ) (tensorPower n T) :=
  not_forall_prod_eq_zero (fun _ a => a) (fun v a => logLeFinrank (c v) a = τ v) (fun _ => ite_eq_left_eq c T)
    fun _ => value_eq_zero_matrix c T

def finProdFinEquivInProof (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨logLeFinrank (c v) (z v) l, add_strict_bound_matrix ..⟩

theorem iff_funext_iff_ext_iff {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    finProdFinEquivInProof c z = τ ↔ ∀ v, logLeFinrank (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, finProdFinEquivInProof]

theorem sum_identity_matrix [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, logLeFinrank (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (finProdFinEquivInProof c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (iff_funext_iff_ext_iff.2 h).symm) (by simp)

theorem log_eq_neg_mul_log [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), zMemRange c T n (fun v l => τ v l) = tensorPower n T := by
  funext z
  rw [sum_identity_matrix (c := c) _ fun _ _ => value_eq_zero_matrix c T]
  exact ite_eq_left_eq c T fun _ => rfl

theorem add_eq_card [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def matrixPadicTensorValuations (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem matrix_eq_prod_matrix {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => matrixPadicTensorValuations (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [matrixPadicTensorValuations, Function.uncurry]

theorem matrix_identity_padic_tensor_valuations {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (tensorPower (m * n) T fun v => matrixPadicTensorValuations (X v) m n (z v)) = tensorPower m (tensorPower n T) z := matrix_eq_prod_matrix T z

theorem matrix_eq_sum_matrix {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (matrixPadicTensorValuations A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [matrixPadicTensorValuations, Function.uncurry]

end ArithmeticProofFramework.FlatRealization
