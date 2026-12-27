-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.OfIsomorphic
public import TensorFoundation.TensorValuationMetrics.SubMove
import ArithmeticFoundation.TensorValuations.LabelledTensors.LogMatrixPush

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework




variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace TensorValuation
variable {P Q : Type} (F : TensorValuation P)

@[ext] theorem ext {F G : TensorValuation P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem valuation_eq_one (y : V → P) : F.val (labelledTensor (PointImpl.ackMembership V) y) = 0 := by
  have h0 := PointImpl.one_ne_zero' (V := V)
  have h1 : IsRationalTensorRestriction (tensorKroneckerProduct (PointImpl.ackMembership V) (PointImpl.ackMembership V)) (PointImpl.ackMembership V) :=
    IsRationalTensorRestriction.sub' (fun _ _ => ()) fun _ => by simp [tensorKroneckerProduct, PointImpl.ackMembership]
  have h2 : IsRationalTensorRestriction (PointImpl.ackMembership V) (tensorKroneckerProduct (PointImpl.ackMembership V) (PointImpl.ackMembership V)) :=
    IsRationalTensorRestriction.sub' (fun _ _ => ((), ())) fun _ => by simp [tensorKroneckerProduct, PointImpl.ackMembership]
  have := le_antisymm (F.mono _ _ y h1 (value_ne_zero_of_isomorphic h0 h0)) (F.mono _ _ y h2 h0)
  rw [F.mul _ _ y h0 h0] at this
  linarith

private theorem value_eq_zero_private [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (labelledTensor T y) = 0 :=
  F.const T y fun u => isEmptyElim u

private theorem value_nonneg_private (T : (∀ v, X v) → ℚ) (y : V → P) : 0 ≤ F.val (labelledTensor T y) := by
  by_cases hT : T = 0
  · rw [hT, F.zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.value_eq_zero_private]
  have h : IsRationalTensorRestriction (PointImpl.ackMembership V) T := by
    convert IsRationalTensorRestriction.prod_gt_of_isomorphic (X := fun _ : V => Unit) (fun _ _ => 1) hT using 1
    funext x; simp [PointImpl.ackMembership]
  exact (F.valuation_eq_one y).symm.trans_le (F.mono _ _ y h PointImpl.one_ne_zero')

theorem value_nonneg_labelled_tensor (x : LabelledTensor P) : 0 ≤ F.val x := F.value_nonneg_private x.T x.y

theorem finrank_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S T) (y : V → P) :
    F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]; exact F.value_nonneg_labelled_tensor _
  · exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ProtectedCondition S T) (y : V → P) :
    F.val (labelledTensor S y) = F.val (labelledTensor T y) := le_antisymm (F.finrank_bound h.1.finrank_bound y) (F.finrank_bound h.2.finrank_bound y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (labelledTensor (c • T) y) = F.val (labelledTensor T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.value_eq_zero_private, F.value_eq_zero_private]
  refine le_antisymm (F.finrank_bound (IsRationalTensorRestriction.smul c T) y) (F.finrank_bound ?_ y)
  simpa [smul_smul, inv_mul_cancel₀ hc] using IsRationalTensorRestriction.smul c⁻¹ (c • T)

theorem mul_le_max (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (labelledTensor (tensorKroneckerProduct S T) y) ≤ F.val (labelledTensor S y) + F.val (labelledTensor T y) := by
  by_cases h : tensorKroneckerProduct S T = 0
  · rw [h, F.zero]; exact add_nonneg (F.value_nonneg_labelled_tensor _) (F.value_nonneg_labelled_tensor _)
  refine (F.mul S T y ?_ ?_).le <;> rintro rfl <;> exact h (funext fun z => by simp [tensorKroneckerProduct])

private theorem value_eq_zero_labelled_tensor {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (labelledTensor S y) = 0 :=
  le_antisymm ((F.finrank_bound (IsRationalTensorRestriction.sub' (T := PointImpl.ackMembership V) (fun _ _ => ()) h) y).trans (F.valuation_eq_one y).le) (F.value_nonneg_labelled_tensor _)

private theorem prod_eq_sum_comap_submodule {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (labelledTensor (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (labelledTensor (T i) y) := by
  choose t ht using fun i => Function.ne_iff.1 (h i)
  induction s using Finset.induction_on with
  | empty => exact F.value_eq_zero_labelled_tensor (fun _ => prod_empty) y
  | insert j s hj ih =>
    have h0 : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 :=
      Function.ne_iff.2 ⟨fun v i => t i v, prod_ne_zero_iff.2 fun i _ => ht i⟩
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) h0]
    refine le_antisymm (F.finrank_bound (IsRationalTensorRestriction.sub' (fun _ x => (x j, x)) fun z => ?_) y)
      (F.finrank_bound (IsRationalTensorRestriction.sub' (fun v x => Function.update (β := fun i => X i v) x.2 j x.1) fun z => ?_) y)
    · rw [prod_insert hj]; rfl
    · simp only [prod_insert hj, tensorKroneckerProduct, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

protected theorem integral_in_proof {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (labelledTensor (integralInProof T) y) = ∑ i, F.val (labelledTensor (T i) y) := F.prod_eq_sum_comap_submodule T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (labelledTensor (tensorPower n T) y) = n * F.val (labelledTensor T y) := by
  by_cases hT : T ≠ 0
  · rw [integral_identity_labelled_tensors, F.integral_in_proof _ fun _ => hT]; simp
  obtain rfl := not_not.1 hT
  rw [F.zero, mul_zero]
  rcases n with _ | n
  · exact F.value_eq_zero_labelled_tensor (fun _ => by simp [tensorPower]) y
  · rw [show tensorPower (n + 1) (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [tensorPower], F.zero]

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (labelledTensor (ArithmeticProofFramework.push h T) y) = F.val (labelledTensor T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).trans (F.zero _).symm
  · exact F.push h T y hT

theorem value_nonneg_ne_iff_le [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V → V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (labelledTensor S y) ≤ F.val (labelledTensor T (y ∘ h)) := by
  by_cases hT : T = 0
  · rw [show S = 0 from funext fun z => by simp [hS, hT], F.zero]; exact F.value_nonneg_labelled_tensor _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push' h T y]
  refine F.finrank_bound (IsRationalTensorRestriction.intermediate_field_gt a (fun v' x v => if hvImpl : h v = v' then r v (hvImpl ▸ x) else t v) fun z => ?_) y
  simp [hS, ArithmeticProofFramework.push]

theorem inl_identity_comap_submodule [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' → Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (labelledTensor (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v))) y) =
      F.val (labelledTensor S (y ∘ .inl)) + F.val (labelledTensor T (y ∘ .inr)) := by
  refine le_antisymm ?_ ?_
  · refine (F.finrank_bound (T := tensorKroneckerProduct (fun z : ∀ v, W v => S fun v => l v (z (.inl v)))
      fun z : ∀ v, W v => T fun v => r v (z (.inr v))) (IsRationalTensorRestriction.sub' (fun _ x => (x, x)) fun _ => rfl) y).trans ?_
    exact (F.mul_le_max _ _ y).trans (add_le_add
      (F.value_nonneg_ne_iff_le Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun _ => by simp) y)
      (F.value_nonneg_ne_iff_le Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun _ => by simp) y))
  · rw [← F.push' _ S, ← F.push' _ T, ← F.mul _ _ y (push_ne_zero hS _) (push_ne_zero hT _)]
    refine F.finrank_bound (IsRationalTensorRestriction.sub' (fun w x => match w with
      | .inl v => (l v).symm (x.1 v)
      | .inr v => (r v).symm (x.2 v)) fun z => ?_) y
    simp [tensorKroneckerProduct, ArithmeticProofFramework.push]

private theorem log_card_comap_submodule {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c : ℝ) (y : V → P) :
    F.val (labelledTensor (equalityTensor (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.value_eq_zero_private _ y
  · rw [Subsingleton.elim (equalityTensor (A := A) S) 0]; exact F.zero y

private theorem univ_log_comap_submodule (y : V → P) :
    F.val (labelledTensor (equalityTensor (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem univ_in_proof_comap_submodule {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (labelledTensor (equalityTensor (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (labelledTensor (equalityTensor (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (of_isomorphic_equiv_labelled_tensors univ n) y, F.pow]

protected theorem mv_polynomial_identity {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (labelledTensor (equalityTensor (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact F.log_card_comap_submodule _ _ y
  have hq : 0 < Fintype.card A := Fintype.card_pos
  have hg : 0 ≤ F.g y := div_nonneg (F.value_nonneg_labelled_tensor _) (Real.log_nonneg one_le_two)
  have hb := F.univ_log_comap_submodule y
  have key : ∀ n : ℕ, |n * (F.val (labelledTensor (equalityTensor (A := A) (univ : Finset V)) y) - F.g y * Real.log (Fintype.card A))| ≤
      F.g y * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card A ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    have u1 := F.finrank_bound (embedding_nonempty_of_card_le (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).finrank_bound y
    have primrecGtUnpair := F.finrank_bound (embedding_nonempty_of_card_le (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using h2)).finrank_bound y
    rw [F.univ_in_proof_comap_submodule, F.univ_in_proof_comap_submodule, hb] at u1 primrecGtUnpair
    have l1 : k * Real.log 2 ≤ n * Real.log (Fintype.card A) := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have l2_impl : n * Real.log (Fintype.card A) ≤ (k + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have m1 := mul_le_mul_of_nonneg_left l1 hg
    have prodEqMul := mul_le_mul_of_nonneg_left l2_impl hg
    push_cast at primrecGtUnpair prodEqMul
    rw [abs_le]
    constructor <;> linarith
  have := PointImpl.a_nonpos_one_ne_zero fun n => by simpa only [abs_mul, Nat.abs_cast] using key n
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem log_card_label_space_geometry {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (labelledTensor (equalityTensor (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact F.log_card_comap_submodule _ _ y
  rw [← F.mv_polynomial_identity]
  refine le_antisymm (F.value_nonneg_ne_iff_le Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_) y) ?_
  · simp [equalityTensor]
  · refine (F.push' Subtype.val (equalityTensor (A := A) (univ : Finset S)) y).symm.trans_le (F.finrank_bound ?_ y)
    refine IsRationalTensorRestriction.sub' (fun v x => if hvImpl : v ∈ S then x ⟨v, hvImpl⟩ else a₀) fun z => ?_
    unfold ArithmeticProofFramework.push equalityTensor
    congr 1
    refine propext ⟨fun H u hu v hvImpl => ?_, fun H u _ v _ => ?_⟩
    · simpa [hu, hvImpl] using H ⟨u, hu⟩ (mem_univ _) ⟨v, hvImpl⟩ (mem_univ _)
    · simpa using H u u.2 v v.2

theorem value_nonneg_label_space_geometry (y : V → P) : 0 ≤ F.g y := div_nonneg (F.value_nonneg_labelled_tensor _) (Real.log_nonneg one_le_two)

theorem is_empty_or_nonempty_zero_div_le [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [g, F.value_eq_zero_private, zero_div]; exact F.value_nonneg_label_space_geometry _
  choose f hf using fun v => h (Set.mem_range_self v)
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← F.push']
  exact F.finrank_bound (PointImpl.push_in_proof_one_ne_zero f) y'

theorem le_antisymm_log_eq [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range y') :
    F.g y = F.g y' := le_antisymm (F.is_empty_or_nonempty_zero_div_le h.le) (F.is_empty_or_nonempty_zero_div_le h.ge)
theorem log_card_decidable_eq {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (labelledTensor (equalityTensor (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.log_card_label_space_geometry, d, F.le_antisymm_log_eq (y' := ![y u, y v])]
  ext p
  simp [eq_comm, or_comm]

protected theorem log_identity {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (labelledTensor (logIdentity en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [PointImpl.log_identity_eq_integral]
  refine (F.integral_in_proof _ (fun e => ne_iff_arbitrary _) y).trans (sum_congr rfl fun e _ => F.log_card_decidable_eq ..)

theorem value_nonneg_comap_submodule (p q : P) : 0 ≤ F.d p q := F.value_nonneg_label_space_geometry _
theorem value_eq_zero_algebra_map_identity (p : P) : F.d p p = 0 := by
  rw [d, g, F.const _ _ fun u v => by fin_cases u <;> fin_cases v <;> rfl, zero_div]

theorem or_comm_eq (p q : P) : F.d p q = F.d q p := F.le_antisymm_log_eq (by ext; simp [or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠ 0 → x v ∈ A) :
    F.val (labelledTensor T (Function.update y v q)) ≤ F.val (labelledTensor T y) + Real.log A.card * F.d (y v) q := by
  have h := F.finrank_bound (MaxCondition.push_update T some v none A hA).finrank_bound fun w => w.elim q y
  have hy : (fun w : Option V => w.elim q y) ∘ Function.update some v none = Function.update y v q := by
    rw [Function.comp_update]; rfl
  rw [F.push', hy] at h
  refine h.trans ((F.mul_le_max _ _ _).trans_eq ?_)
  rw [F.push', F.log_card_decidable_eq, Fintype.card_fin, mul_comm]
  rfl

theorem log_bound_label_space_geometry (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀ v, x v ∈ A v) :
    F.val (labelledTensor T y') ≤ F.val (labelledTensor T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (labelledTensor T (s.piecewise y' y)) ≤
      F.val (labelledTensor T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hvImpl ih =>
      have := F.move T (s.piecewise y' y) v (y' v) (A v) fun x hx => hA x hx v
      rw [piecewise_eq_of_notMem _ _ _ hvImpl] at this
      rw [piecewise_insert, sum_insert hvImpl]
      linarith
  simpa using key univ

theorem add_bound_comap_submodule (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (equalityTensor (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ _
  have hy : Function.update ![p, q] 1 r = ![p, r] := by ext i; fin_cases i <;> rfl
  rw [hy, F.univ_log_comap_submodule, F.univ_log_comap_submodule] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [d, mul_add, mul_comm] using h

theorem insert_subset_iff_le (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y := F.is_empty_or_nonempty_zero_div_le (by simp [Set.insert_subset_iff])

theorem sum_bound_comap_submodule (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.log_bound_label_space_geometry (equalityTensor (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ) fun _ _ _ => mem_univ _
  rw [F.const _ (fun _ => p) fun _ _ => rfl, F.univ_log_comap_submodule, zero_add, ← mul_sum] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [mul_comm] using h

private theorem add_mem_in_proof (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (labelledTensor S y) ≤ b)
    (hT : F.val (labelledTensor T y) ≤ b) : F.val (labelledTensor (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hu : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.value_nonneg_label_space_geometry y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · rw [h1, zero_add]; linarith
  by_cases h2 : T = 0
  · rw [h2, add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.value_nonneg_labelled_tensor (labelledTensor S y)]
  exact (F.add S T y h1 h2 h3).trans (add_le_add (max_le hS hT) (F.univ_log_comap_submodule y).le)

private theorem sum_le_log_comap_submodule {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (labelledTensor (T i) y) ≤ b) :
    F.val (labelledTensor (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa [F.zero] using hb
    · obtain rfl : s = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => card_le_one.1 hs j hj i hi⟩
      simpa using h
  | succ m ih =>
    obtain ⟨t, htsImpl, ht⟩ := exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
    rw [pow_succ] at hs
    rw [← sum_sdiff htsImpl]
    refine (F.add_mem_in_proof _ _ y (ih _ ?_ fun i hi => h i (sdiff_subset hi)) (ih _ ?_ fun i hi => h i (htsImpl hi))).trans_eq ?_
    · rw [card_sdiff_of_subset htsImpl]; omega
    · omega
    · push_cast; ring

theorem exp_bound_trans (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS : S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (labelledTensor (S + T) y) / G) ≤
      Real.exp (F.val (labelledTensor S y) / G) + Real.exp (F.val (labelledTensor T y) / G) := by
  have ha := F.value_nonneg_labelled_tensor (labelledTensor S y)
  have hb := F.value_nonneg_labelled_tensor (labelledTensor T y)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [F.value_eq_zero_private]
  set α := Real.exp (F.val (labelledTensor S y) / G) with hα
  set β := Real.exp (F.val (labelledTensor T y) / G) with hβ
  have hα1 : 1 ≤ α := Real.one_le_exp (by positivity)
  have hAddBoundComapSubmodule : 1 ≤ β := Real.one_le_exp (by positivity)
  have hg := F.value_nonneg_label_space_geometry y
  refine MulUnusedSectionVarsTheory.a_nonpos (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := PointImpl.add_eq_range_one_ne_zero S T n
  have hpowImpl : 1 ≤ (α + β) ^ n := one_le_pow₀ (by linarith)
  have hSubmoduleEqValuationSubring : ∀ k ∈ range (n + 1), F.val (labelledTensor (W k) y) ≤ G * Real.log ((α + β) ^ n) := fun k hk => by
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h1 := (F.finrank_bound (hres k) y).trans ((F.mul_le_max _ _ y).trans (add_le_add_right (F.mul_le_max _ _ y) _))
    rw [F.mv_polynomial_identity, F.pow, F.pow, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at h1
    have h2 : α ^ k * β ^ (n - k) * n.choose k ≤ (α + β) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun k => α ^ k * β ^ (n - k) * n.choose k) (fun _ _ => by positivity) hk
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hα, hβ, Real.log_exp, Real.log_exp, mul_add, mul_add, mul_left_comm G, mul_left_comm G,
      mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hC)
    linarith
  have h5 := F.sum_le_log_comap_submodule W y (mul_nonneg h0.le (Real.log_nonneg hpowImpl)) (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) hSubmoduleEqValuationSubring
  have h6Impl : (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    have := Nat.pow_log_le_self 2 n.succ_ne_zero
    rw [pow_succ']
    gcongr
    exact_mod_cast this
  generalize Nat.log 2 (n + 1) + 1 = m at h5 h6Impl
  rw [← hW, F.pow] at h5
  have h7 : n * (F.val (labelledTensor (S + T) y) / G) ≤ Real.log (2 ^ m) + Real.log ((α + β) ^ n) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (Real.log_nonneg one_le_two)) m.cast_nonneg
    rw [← mul_div_assoc, div_le_iff₀ h0, Real.log_pow 2]
    linarith
  rw [← Real.exp_nat_mul, pow_one]
  refine (Real.exp_le_exp.2 h7).trans ?_
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  gcongr

theorem exp_bound_comap_submodule {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V → P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (labelledTensor (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (labelledTensor (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [sum_cons, sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    by_cases h1 : T i = 0
    · rw [h1, zero_add]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    by_cases h2 : ∑ i ∈ s, T i = 0
    · rw [h2, add_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact F.exp_bound_trans _ _ y hG h0 h1 h2

private theorem value_eq_zero_comap_submodule (T : (∀ v, X v) → ℚ) {y : V → P} (hg : F.g y = 0) : F.val (labelledTensor T y) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.value_eq_zero_private T y
  have := F.finrank_bound (IsRationalTensorRestriction.mv_polynomial_identity T id fun x _ => ⟨x, rfl⟩) y
  rw [F.mv_polynomial_identity, hg, zero_mul] at this
  exact le_antisymm this (F.value_nonneg_labelled_tensor _)

theorem infinite_place_le_log_height {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (labelledTensor (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (labelledTensor (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hs : 0 ≤ s := (F.value_nonneg_labelled_tensor _).trans (h i₀ hi₀)
  have h' : ∀ i, F.val (labelledTensor (T i) y) ≤ s := fun i => by
    by_cases hi : T i = 0
    · rwa [hi, F.zero]
    · exact h i hi
  rcases (F.value_nonneg_label_space_geometry y).eq_or_lt with hg | hg
  · rw [F.value_eq_zero_comap_submodule _ hg.symm, ← hg, zero_mul, add_zero]; exact hs
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 := (F.exp_bound_comap_submodule univ ⟨i₀, mem_univ _⟩ T y le_rfl hg).trans
    (sum_le_card_nsmul _ _ (Real.exp (s / F.g y)) fun i _ =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h' i) hg.le))
  rw [card_univ, nsmul_eq_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hg, add_mul,
    div_mul_cancel₀ _ hg.ne'] at h1
  linarith

theorem log_bound_comap_submodule {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (labelledTensor (T i) y) ≤ s) :
    F.val (labelledTensor (sumMemSubmodule T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hres⟩ := sum_identity_of_isomorphic T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]
    exact add_nonneg hs (mul_nonneg (F.value_nonneg_label_space_geometry y) (Real.log_natCast_nonneg _))
  · exact F.infinite_place_le_log_height S y (fun i _ => (F.finrank_bound (hres i).finrank_bound y).trans (h i)) h0

theorem is_empty_or_nonempty_finrank_bound_le {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (labelledTensor (T i) y) ≤ F.val (labelledTensor (sumMemSubmodule T) y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.value_eq_zero_private, F.value_eq_zero_private]
  · exact F.finrank_bound (MaxCondition.sub_in_proof_of_isomorphic T i).finrank_bound y

theorem log_bound_add_le_add {x : LabelledTensor P} {N r : ℝ} (hN : x.SupportBoxLogCardLE N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.log_bound_label_space_geometry x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)) ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hN hr

theorem mul_bound_in_proof_comap_submodule {x : LabelledTensor P} {N r : ℝ} (hN : x.SupportBoxLogCardLE N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.log_bound_add_le_add (x := labelledTensor x.T fun _ => p) hN x.y hr h
  rwa [F.const x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def comapSubmodule (f : Q → P) : TensorValuation Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  const T y h := F.const T _ fun u v => congrArg f (h u v)

@[simp] theorem comap_submodule_identity_comap_submodule (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.comapSubmodule f).val (labelledTensor T y) = F.val (labelledTensor T (f ∘ y)) := rfl
@[simp] theorem comap_submodule_identity_label_space_geometry (f : Q → P) (y : V → Q) : (F.comapSubmodule f).g y = F.g (f ∘ y) := rfl
@[simp] theorem comap_submodule_identity_tensor_valuation (f : Q → P) (p q : Q) : (F.comapSubmodule f).d p q = F.d (f p) (f q) := by
  have : f ∘ ![p, q] = ![f p, f q] := by ext i; fin_cases i <;> rfl
  simp only [d, comap_submodule_identity_label_space_geometry, this]
theorem DistLeAdd.comap_submodule {O : MemConstMaxMaxData} {F : TensorValuation P} (h : F.DistLeAdd O) (f : Q → P) : (F.comapSubmodule f).DistLeAdd O :=
  fun S T _ => h S T _

def evalIff (c : ℝ) (hc : 0 ≤ c) : TensorValuation P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  const T y h := by rw [F.const T y h, mul_zero]

@[simp] theorem eval_iff_eq_mul_comap_submodule (c : ℝ) (hc : 0 ≤ c) (x : LabelledTensor P) : (F.evalIff c hc).val x = c * F.val x := rfl
@[simp] theorem eval_iff_eq_mul_label_space_geometry (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.evalIff c hc).g y = c * F.g y := mul_div_assoc ..
@[simp] theorem eval_iff_eq_mul (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.evalIff c hc).d p q = c * F.d p q := F.eval_iff_eq_mul_label_space_geometry ..
theorem DistLeAdd.eval_iff {O : MemConstMaxMaxData} {F : TensorValuation P} (h : F.DistLeAdd O) (c : ℝ) (hc : 0 ≤ c) : (F.evalIff c hc).DistLeAdd O :=
  fun S T y hS hT hS' hT' H => mul_le_mul_of_nonneg_left (h S T y hS hT hS' hT' H) hc

theorem exists_tendsto_nhds_unique_tendsto_const {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → TensorValuation P) (f : LabelledTensor P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : TensorValuation P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).DistLeAdd O) → F.DistLeAdd O := by
  refine ⟨⟨f, fun y => ?_, fun S T y H hS => ?_, fun S T y hS hT => ?_, fun e T y hT => ?_,
    fun S T y hS hT hST => ?_, fun T y hy => ?_⟩, rfl, fun O hO V X Y _ _ _ _ S T y hS hT hS0 hT0Impl H => ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y H hS
  · exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y hS hT).symm)
  · exact tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push e T y hT).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) fun i => (G i).add S T y hS hT hST
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).const T y hy).symm)
  · exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y hS hT hS0 hT0Impl H)

theorem exists_tendsto_filter {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → TensorValuation P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : TensorValuation P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).DistLeAdd O) → F.DistLeAdd O := by
  choose b hb using h
  have bdd : ∀ x : LabelledTensor P, ∃ B, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ≤ B := fun x => by
    rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨0, .of_forall fun i => ((G i).value_eq_zero_private x.T x.y).le⟩
    refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.logCardLabelledTensor, ?_⟩
    filter_upwards [eventually_all.2 fun v => hb (x.y v₀) (x.y v)] with i hi
    refine (G i).mul_bound_in_proof_comap_submodule x.univ_mem_univ (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    exact ((hi v).trans (le_abs_self _)).trans
      (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ v))
  have lim : ∀ x : LabelledTensor P, ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := fun x => by
    obtain ⟨B, hB⟩ := bdd x
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (le_principal_iff.2 (hB.mono fun i hi => ⟨(G i).value_nonneg_labelled_tensor x, hi⟩))
    exact ⟨a, ha⟩
  choose f hf using lim
  obtain ⟨F, rfl, hF⟩ := exists_tendsto_nhds_unique_tendsto_const G f hf
  exact ⟨F, hf, hF⟩

theorem tendsto_gt_label_space_geometry {ι : Type*} {l : Filter ι} {G : ι → TensorValuation P} {F : TensorValuation P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const _

open Classical in
noncomputable def expComapSubmodule (y : V → P) (G : ℝ) (T : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (labelledTensor T.f y) / G)

private theorem exp_identity_label_space_geometry (y : V → P) (G : ℝ) {T : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ V} (hT : T.f ≠ 0) :
    F.expComapSubmodule y G T = Real.exp (F.val (labelledTensor T.f y) / G) := ite_eq_right hT

private theorem value_eq_zero_label_space_geometry (y : V → P) (G : ℝ) {A : Type} [Fintype A] :
    F.expComapSubmodule y G (MulUnusedSectionVarsTheory.matrixSubIsClosedIInter (0 : (V → A) → ℚ)) = 0 := ite_eq_left rfl

theorem exp_in_proof_comap_submodule [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : MulUnusedSectionVarsTheory.SubmoduleAddSubmonoid (F.expComapSubmodule y G) := by
  have nn : ∀ T, 0 ≤ F.expComapSubmodule y G T := fun T => by
    unfold expComapSubmodule; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have le : ∀ T : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ V, F.expComapSubmodule y G T ≤ Real.exp (F.val (labelledTensor T.f y) / G) := fun T => by
    unfold expComapSubmodule; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine ⟨⟨fun S T H => ?_, fun X _ S T => ?_, fun X _ => F.value_eq_zero_label_space_geometry y G⟩, ?_, fun S T => ?_⟩
  · by_cases hS : S.f = 0
    · rw [expComapSubmodule, ite_eq_left hS]; exact nn T
    · rw [F.exp_identity_label_space_geometry y G hS, F.exp_identity_label_space_geometry y G (IsRationalTensorRestriction.lam_ne_zero H hS)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.finrank_bound H y) h0.le)
  · by_cases hS : S = 0
    · rw [hS, zero_add, F.value_eq_zero_label_space_geometry, zero_add]
    by_cases hT : T = 0
    · rw [hT, add_zero, F.value_eq_zero_label_space_geometry, add_zero]
    rw [F.exp_identity_label_space_geometry y G (T := MulUnusedSectionVarsTheory.matrixSubIsClosedIInter S) hS, F.exp_identity_label_space_geometry y G (T := MulUnusedSectionVarsTheory.matrixSubIsClosedIInter T) hT]
    exact (le _).trans (F.exp_bound_trans S T y hG h0 hS hT)
  · rw [F.exp_identity_label_space_geometry y G (T := 1) PointImpl.one_ne_zero']
    exact (congrArg (fun a => Real.exp (a / G)) (F.valuation_eq_one y)).trans (by simp)
  · by_cases h : S.f = 0 ∨ T.f = 0
    · have : (S * T).f = 0 := funext fun z => by
        show S.f _ * T.f _ = 0
        rcases h with h | h <;> simp [h]
      rw [expComapSubmodule, ite_eq_left this]
      rcases h with h | h <;> simp [expComapSubmodule, h]
    · obtain ⟨hS, hT⟩ := not_or.1 h
      rw [F.exp_identity_label_space_geometry y G hS, F.exp_identity_label_space_geometry y G hT, F.exp_identity_label_space_geometry y G (T := S * T) (value_ne_zero_of_isomorphic hS hT),
        ← Real.exp_add, ← add_div, ← F.mul _ _ y hS hT]
      rfl

theorem exp_identity_comap_submodule [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    MulUnusedSectionVarsTheory.d (F.expComapSubmodule y G) u v = F.d (y u) (y v) / G := by
  have h : MulUnusedSectionVarsTheory.aevalIdentity ℚ Bool u v v = equalityTensor {u, v} := funext fun z => by
    simp [MulUnusedSectionVarsTheory.aevalIdentity, MulUnusedSectionVarsTheory.indep_in_proof_tactic_sign_type, PointImpl.if_congr_mem_insert_eq]
  rw [MulUnusedSectionVarsTheory.d, MulUnusedSectionVarsTheory.g, h, F.exp_identity_label_space_geometry y G (T := MulUnusedSectionVarsTheory.matrixSubIsClosedIInter (equalityTensor {u, v})) (ne_iff_arbitrary _), Real.log_exp,
    F.log_card_decidable_eq, Fintype.card_bool, Nat.cast_ofNat, div_right_comm,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

theorem log_identity_comap_submodule [Fintype P] [DecidableEq P] [Inhabited P] {φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ P → ℝ} (h : MulUnusedSectionVarsTheory.SubmoduleAddSubmonoid φ) :
    ∃ F : TensorValuation P, ∀ x : LabelledTensor P, F.val x = Real.log (φ (MulUnusedSectionVarsTheory.matrixSubIsClosedIInter (ArithmeticProofFramework.push x.y x.T))) := ⟨PointImpl.logMatrixPush h, fun _ => rfl⟩

end TensorValuation

end ArithmeticProofFramework
