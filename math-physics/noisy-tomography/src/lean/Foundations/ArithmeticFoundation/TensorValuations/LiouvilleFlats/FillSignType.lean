-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmodule

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {P V V' : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

def TensorValuation.CondSuccCondition (F : TensorValuation P) (x : (∀ v, X v) → ℚ) (y : V → P) (θ δ h s : ℝ) : Prop :=
  ∃ (D : (∀ v, X v) → ℚ) (Z : (∀ v, X v) → ℤ),
    (∀ z, |θ * x z - D z - Z z| ≤ δ) ∧ (∀ z, |(D z : ℝ)| ≤ h) ∧ F.val (labelledTensor D y) ≤ s

namespace TensorValuation.CondSuccCondition

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem mono (H : F.CondSuccCondition x y θ δ h s) {δ' h' s' : ℝ} (hδ : δ ≤ δ') (hh : h ≤ h') (hs : s ≤ s') :
    F.CondSuccCondition x y θ δ' h' s' :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, fun z => (h1 z).trans hδ, fun z => (h2 z).trans hh, h3.trans hs⟩

theorem value_nonneg_labelled_tensor (H : F.CondSuccCondition x y θ δ h s) : 0 ≤ s :=
  let ⟨_, _, _, _, h3⟩ := H
  (F.value_nonneg_labelled_tensor _).trans h3

theorem z_x_condition_y [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (f : V → V') {y : V' → P}
    (H : F.CondSuccCondition x (y ∘ f) θ δ h s) {S : (∀ v, X' v) → ℚ} (r : ∀ v, X' (f v) → X v)
    (hS : ∀ z, S z = x fun v => r v (z (f v))) : F.CondSuccCondition S y θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨fun z => D fun v => r v (z (f v)), fun z => Z fun v => r v (z (f v)), fun z => ?_, fun z => h2 _, ?_⟩
  · rw [hS]
    exact h1 _
  · exact (F.value_nonneg_ne_iff_le f _ D (fun _ _ => 1) r (fun _ => by simp) y).trans h3

theorem intermediate_field_gt (H : F.CondSuccCondition x y θ δ h s) {S : (∀ v, Y v) → ℚ} (r : ∀ v, Y v → X v)
    (hS : ∀ z, S z = x fun v => r v (z v)) : F.CondSuccCondition S y θ δ h s :=
  z_x_condition_y id H r hS

theorem fill_push [Fintype V'] [DecidableEq V'] (f : V → V') {y : V' → P} (t : ∀ v, X v)
    (H : F.CondSuccCondition (ArithmeticProofFramework.push f x) y θ δ h s) : F.CondSuccCondition x (y ∘ f) θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  let fill : (∀ v, X v) → V' → ∀ v, X v := fun z v' v => if f v = v' then z v else t v
  refine ⟨fun z => D (fill z), fun z => Z (fill z), fun z => ?_, fun z => h2 _, ?_⟩
  · simpa [ArithmeticProofFramework.push, fill] using h1 (fill z)
  · rw [← F.push']
    refine (F.finrank_bound (IsRationalTensorRestriction.sub' (fun v' w v => if f v = v' then w v else t v) fun z => ?_) y).trans h3
    refine congrArg D (funext fun v' => funext fun v => ?_)
    by_cases hvImpl : f v = v'
    · subst hvImpl
      simp [fill]
    · simp [fill, hvImpl]

theorem move (H : F.CondSuccCondition x y θ δ h s) {N r : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : V → P)
    (hr : 0 ≤ r) (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.CondSuccCondition x y' θ δ h (s + r * N) := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨D, Z, h1, h2, le_trans ?_ (add_le_add_left h3 _)⟩
  exact F.log_bound_add_le_add (x := labelledTensor D y) ((labelledTensor D y).univ_mem_univ.mono hN) y' hr hy

theorem kronecker_map_eq_trace (H : F.CondSuccCondition x y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ} (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.CondSuccCondition (ArithmeticProofFramework.tensorKroneckerProduct x b) y θ (δ * β) (h * β) (s + F.val (labelledTensor b y)) := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  choose n hn using hb
  refine ⟨ArithmeticProofFramework.tensorKroneckerProduct D b, fun z => Z (fun v => (z v).1) * n fun v => (z v).2, fun z => ?_, fun z => ?_,
    (F.mul_le_max _ _ y).trans (add_le_add_left h3 _)⟩
  · have key := mul_le_mul (h1 fun v => (z v).1) (hβ fun v => (z v).2) (abs_nonneg _)
      ((abs_nonneg _).trans (h1 fun v => (z v).1))
    rw [← abs_mul] at key
    convert key using 2
    simp only [ArithmeticProofFramework.tensorKroneckerProduct, hn]
    push_cast
    ring
  · simp only [ArithmeticProofFramework.tensorKroneckerProduct, Rat.cast_mul, abs_mul]
    exact mul_le_mul (h2 _) (hβ _) (abs_nonneg _) ((abs_nonneg _).trans (h2 fun v => (z v).1))

omit [∀ v, Fintype (U v)] in
private theorem sum_le_card_fill_sign_type (A : ∀ v, U v → X v → SignType) (u : ∀ v, U v) {E : (∀ v, X v) → ℝ}
    (hE : ∀ z, |E z| ≤ δ) : |∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * E z| ≤ Fintype.card (∀ v, X v) * δ := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ fun z _ => ?_).trans_eq (nsmul_eq_mul ..))
  rw [abs_mul, abs_prod]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hE z)
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
  cases A v (u v) (z v) <;> simp

omit [∀ v, Fintype (U v)] in
private theorem card_eq_sum_fill_sign_type (A : ∀ v, U v → X v → SignType) (T : (∀ v, X v) → ℚ) (u : ∀ v, U v) :
    (card_labelled_tensor A T u : ℝ) = ∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℝ)) * T z := by
  simp only [card_labelled_tensor, applyTensorMaps, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
  refine sum_congr rfl fun z _ => congrArg (· * _) (prod_congr rfl fun v _ => ?_)
  cases A v (u v) (z v) <;> simp

theorem card_labelled_tensor (H : F.CondSuccCondition x y θ δ h s) (A : ∀ v, U v → X v → SignType) :
    F.CondSuccCondition (ArithmeticProofFramework.card_labelled_tensor A x) y θ (Fintype.card (∀ v, X v) * δ) (Fintype.card (∀ v, X v) * h) s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨ArithmeticProofFramework.card_labelled_tensor A D, fun u => ∑ z : ∀ v, X v, (∏ v, (A v (u v) (z v) : ℤ)) * Z z, fun u => ?_, fun u => ?_,
    (F.finrank_bound ⟨_, fun _ => rfl⟩ y).trans h3⟩
  · convert sum_le_card_fill_sign_type A u h1 using 2
    simp only [card_eq_sum_fill_sign_type, Int.cast_sum, Int.cast_mul, Int.cast_prod, SignType.intCast_cast, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  · rw [card_eq_sum_fill_sign_type]
    exact sum_le_card_fill_sign_type A u h2

theorem mpr_in_proof {ι : Type} [Fintype ι] {T : ι → (∀ v, X v) → ℚ} {a : ι → ℝ} (H : ∀ j, F.CondSuccCondition (T j) y (a j) δ h s)
    (hs : 0 ≤ s) {acc : ℝ} {Z₀ : (∀ v, X v) → ℤ} (hx : ∀ z, |θ * x z - ∑ j, a j * T j z - Z₀ z| ≤ acc) :
    F.CondSuccCondition x y θ (acc + Fintype.card ι * δ) (Fintype.card ι * h) (s + F.g y * Real.log (Fintype.card ι)) := by
  choose D Z h1 h2 h3 using H
  refine ⟨∑ j, D j, Z₀ + ∑ j, Z j, fun z => ?_, fun z => ?_, ?_⟩
  · have hsum : |∑ j, (a j * T j z - D j z - Z j z)| ≤ Fintype.card ι * δ :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ fun j _ => h1 j z).trans_eq (nsmul_eq_mul ..))
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (hx z) hsum))
    simp only [Finset.sum_apply, Pi.add_apply, sum_sub_distrib]
    push_cast
    ring_nf
  · rw [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ h fun j _ => h2 j z).trans_eq (nsmul_eq_mul ..))
  · by_cases h0 : ∑ j, D j = 0
    · rw [h0, F.zero]
      exact add_nonneg hs (mul_nonneg (F.value_nonneg_label_space_geometry y) (Real.log_natCast_nonneg _))
    · exact F.infinite_place_le_log_height D y (fun j _ => h3 j) h0

end TensorValuation.CondSuccCondition

end ArithmeticProofFramework
