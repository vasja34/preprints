-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.OfIsomorphic

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework



variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def MaxConditionCondition (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ MaxCondition ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem MaxCondition.smul_apply_height_maximum (h : MaxCondition S T) (c : ℚ) : MaxCondition (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [smul_apply_smul_eq_mul_eq, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem MaxCondition.apply_ite_cast [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : MaxCondition ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine MaxCondition.intermediate_field_gt (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem MaxConditionCondition.log_bound_is_closed_i_inter_prod_p_unit (h : MaxConditionCondition H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem MaxCondition.one_pos_height_maximum (h : MaxCondition S T) (hH : 1 ≤ H) : MaxConditionCondition H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem IsRationalTensorRestriction.exists_card_pos_card [Nonempty V] (h : IsRationalTensorRestriction S T) : ∃ H, MaxConditionCondition H S T := by
  obtain ⟨q, hq, h⟩ := h.card_pos_of_isomorphic
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem MaxConditionCondition.mono (h : MaxConditionCondition H S T) (hH : H ≤ H') : MaxConditionCondition H' S T :=
  let ⟨q, hq, hMvPolynomialDivisibility, h⟩ := h
  ⟨q, hq, hMvPolynomialDivisibility.trans hH, h⟩

protected theorem MaxConditionCondition.trans (h : MaxConditionCondition H S T) (h' : MaxConditionCondition H' T U) : MaxConditionCondition (H * H') S U := by
  obtain ⟨q, hq, hMvPolynomialDivisibility, h⟩ := h
  obtain ⟨q', hq', hHqHeightMaximum, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hMvPolynomialDivisibility hHqHeightMaximum (by positivity) ((Nat.cast_nonneg q).trans hMvPolynomialDivisibility)
  · have := (h.smul_apply_height_maximum q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem MaxConditionCondition.le_rfl_protected_sub (h : MaxConditionCondition H S T) (h' : MaxCondition T U) : MaxConditionCondition H S U := by
  simpa using h.trans (h'.one_pos_height_maximum le_rfl)

theorem MaxCondition.le_mul_of_one_le_right_zero_le_one (h : MaxCondition S T) (h' : MaxConditionCondition H T U) : MaxConditionCondition H S U := by
  simpa using (h.one_pos_height_maximum le_rfl).trans h'

protected theorem MaxConditionCondition.kronecker_map_eq_trace {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : MaxConditionCondition H S T) (h' : MaxConditionCondition H' S' T') : MaxConditionCondition (H * H') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  obtain ⟨q, hq, hMvPolynomialDivisibility, h⟩ := h
  obtain ⟨q', hq', hHqHeightMaximum, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hMvPolynomialDivisibility hHqHeightMaximum (by positivity) ((Nat.cast_nonneg q).trans hMvPolynomialDivisibility)
  · convert h.kronecker_map_eq_trace h' using 1
    funext z
    simp only [tensorKroneckerProduct, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem MaxConditionCondition.integral_in_proof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, MaxConditionCondition (H i) (S i) (T i)) :
    MaxConditionCondition (∏ i, H i) (integralInProof S) (integralInProof T) := by
  choose q hq hMvPolynomialDivisibility h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => hMvPolynomialDivisibility i
  · convert MaxCondition.integral_in_proof h using 1
    funext z
    simp [integralInProof, prod_mul_distrib]

protected theorem MaxConditionCondition.finrank_eq_submodule (h : MaxConditionCondition H S T) (n : ℕ) : MaxConditionCondition (H ^ n) (tensorPower n S) (tensorPower n T) := by
  simpa [integral_identity_labelled_tensors] using MaxConditionCondition.integral_in_proof (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem MaxConditionCondition.exists_eq_add_of_le_ne_iff [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : MaxConditionCondition (H ^ (n - m)) (tensorPower m T) (tensorPower n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have hBB : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 ht0Impl) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) hBB k
  · have h1 : MaxCondition ((t : ℚ) ^ k • tensorPower m T) (tensorKroneckerProduct (tensorPower m T) (tensorPower k T)) :=
      MaxCondition.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [tensorKroneckerProduct, tensorPower, ht, mul_comm]
    have h2 := ((MaxCondition.apply_ite_cast (t.sign ^ k) _).trans h1).trans (single_eq_mul T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem univ_sum_prod_type [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    applyTensorMaps B (tensorKroneckerProduct (equalityTensor (A := A) univ) T) x = ∑ a, applyTensorMaps (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [applyTensorMaps]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [tensorKroneckerProduct, equalityTensor, this]
  · intro p
    simp [tensorKroneckerProduct, equalityTensor]

theorem MaxCondition.exists_span_univ [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : MaxCondition S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, MaxCondition (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => applyTensorMaps (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, univ_sum_prod_type, Finset.sum_apply]

end ArithmeticProofFramework
