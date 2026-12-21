-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.OneNeZero
public import TensorFoundation.TensorValuationMetrics.SubMove

@[expose] public section

open Finset

namespace ArithmeticProofFramework.PointImpl



variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ P → ℝ}

def matrixPush (φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ := φ (MulUnusedSectionVarsTheory.matrixSubIsClosedIInter (push y T))

variable (h : MulUnusedSectionVarsTheory.SubmoduleAddSubmonoid φ) (y : V → P)
include h

theorem matrix_push_nonneg (T : (∀ v, X v) → ℚ) : 0 ≤ matrixPush φ y T := h.value_nonneg_labelled_tensor _

theorem value_eq_zero_log_matrix_push : matrixPush φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem one_le_matrix_push {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ matrixPush φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.log_bound_is_closed_i_inter_prod_p_unit _ (fun _ => t) ht

theorem matrix_push_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : IsRationalTensorRestriction S T) : matrixPush φ y S ≤ matrixPush φ y T :=
  h.finrank_bound (H.push y)

theorem matrix_push_identity_log_matrix_push (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    matrixPush φ y (tensorKroneckerProduct S T) = matrixPush φ y S * matrixPush φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.intermediate_field_gt (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.intermediate_field_gt (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem matrix_push_identity (T : (∀ v, X v) → ℚ) (n : ℕ) : matrixPush φ y (tensorPower n T) = matrixPush φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.intermediate_field_gt (fun _ x i v => x v i) fun _ => rfl
  · exact h.intermediate_field_gt (fun _ x v i => x i v) fun _ => rfl

theorem matrix_push_bound_log_matrix_push {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    matrixPush φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, matrixPush φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [matrixPush, this]
  exact h.mpr_in_proof s _

omit y in
theorem matrix_push_identity_labelled_tensors {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    matrixPush φ y (push f T) = matrixPush φ (y ∘ f) T :=
  le_antisymm (h.intermediate_field_gt (fun _ x v => x (f v) v) fun _ => rfl) (h.intermediate_field_gt (fun _ x _ => x) fun _ => rfl)

theorem matrix_push_le_one (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : matrixPush φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [matrixPush, this]
  exact h.log_height_le_finrank_sub_is_closed_i_inter p T

theorem matrix_push_le_max [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    matrixPush φ y (S + T) ≤
      max (matrixPush φ y S) (matrixPush φ y T) * matrixPush φ y (equalityTensor (A := Bool) (univ : Finset V)) := by
  set u := matrixPush φ y (equalityTensor (A := Bool) (univ : Finset V)) with hu
  set m := max (matrixPush φ y S) (matrixPush φ y T) with hm
  have hu1 : 1 ≤ u := one_le_matrix_push h y (ne_iff_arbitrary _)
  have hm1 : 1 ≤ m := (one_le_matrix_push h y hS).trans (le_max_left ..)
  refine MulUnusedSectionVarsTheory.a_nonpos (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := add_eq_range_one_ne_zero S T n
  rw [← matrix_push_identity h, hW]
  refine (matrix_push_bound_log_matrix_push h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : matrixPush φ y (equalityTensor (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← matrix_push_identity h]
    refine matrix_push_bound h y ((embedding_nonempty_of_card_le (B := Fin n → Bool) _ ?_).trans (of_isomorphic_equiv_labelled_tensors _ n).2).finrank_bound
    simpa using Nat.choose_le_two_pow n k
  refine (matrix_push_bound h y (hres k)).trans ?_
  rw [matrix_push_identity_log_matrix_push h, matrix_push_identity_log_matrix_push h, matrix_push_identity h, matrix_push_identity h, mul_pow, mul_comm (m ^ n)]
  have hS0 := matrix_push_nonneg h y S
  have hT0Impl := matrix_push_nonneg h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem log_eq_zero_log_matrix_push (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (matrixPush φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, value_eq_zero_log_matrix_push h, Real.log_zero]
  · rw [le_antisymm (matrix_push_le_one h y T hy) (one_le_matrix_push h y hT), Real.log_one]

omit y in
noncomputable def logMatrixPush : TensorValuation P where
  val x := Real.log (matrixPush φ x.y x.T)
  zero y := by rw [value_eq_zero_log_matrix_push h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (one_le_matrix_push h y hS)) (matrix_push_bound h y H)
  mul S T y hS hT := by
    rw [matrix_push_identity_log_matrix_push h, Real.log_mul (one_pos.trans_le (one_le_matrix_push h y hS)).ne'
      (one_pos.trans_le (one_le_matrix_push h y hT)).ne']
  push f T y _ := by rw [matrix_push_identity_labelled_tensors h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_eq_zero_log_matrix_push h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (one_le_matrix_push h y hS)
    have h2 := one_pos.trans_le (one_le_matrix_push h y hT)
    have h3 := one_pos.trans_le (one_le_matrix_push h y (ne_iff_arbitrary (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (one_le_matrix_push h y hST)) (matrix_push_le_max h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (matrixPush φ y S) (matrixPush φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  const T y hy := log_eq_zero_log_matrix_push h y T hy

end ArithmeticProofFramework.PointImpl
