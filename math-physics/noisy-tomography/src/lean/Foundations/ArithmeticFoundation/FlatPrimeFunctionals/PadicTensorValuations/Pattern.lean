-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.DetEqUniv
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.UniformMordellCountSharpEqRoot
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.Kernel

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory

variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)] {m ν : ℕ}
  {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v) {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) → ℚ :=
  detEqUniv (Ξ := fun v => Fin ν → X v) r θ fun t => uniformMordellCountSharpEqRoot Y E ν (c t)

variable (Y E θ) in
def evalEqMulPattern (k : ℝ) : (∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem icc_le_log {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp only [hn, Int.cast_sum, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

theorem integral_in_proof_pattern (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (evalEqMulPattern Y E r θ k) := fun x => by
  rw [evalEqMulPattern, Finset.sum_apply]
  refine (icc_le_log (D := 1) fun c => ?_).imp fun n hn => hn.trans (one_mul _)
  split_ifs
  · simpa [pattern] using sum_identity_det_eq_univ r hθ (fun t => pow_identity_uniform_mordell_count_sharp_eq_root (N := 1) hY (fun w => by simpa using hE w) ν (c t)) x
  · exact ⟨0, by simp⟩

theorem exists_sum_apply_sum_sub_distrib (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, detEqUniv (Ξ := fun v => Fin ν → X v) r θ (fun _ => tensorPower ν (Y + E)) x - evalEqMulPattern Y E r θ k x = N ^ e * n := by
  rw [add_eq_sum_uniform_mordell_count_sharp_eq_root, sum_apply_prod_sum_gt, evalEqMulPattern, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine icc_le_log fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  obtain ⟨n, hn⟩ := sum_identity_det_eq_univ r hθ (fun t => pow_identity_uniform_mordell_count_sharp_eq_root hY hE ν (c t)) x
  have hsum : ((∑ t, (ν - c t) : ℕ) : ℝ) = ν * (m + 1) ^ Fintype.card V - ∑ t, ((c t : ℕ) : ℝ) := by
    simp [Nat.cast_sub (Nat.le_of_lt_succ (c _).2), mul_comm]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show e ≤ ∑ t, (ν - c t) from Nat.cast_le (α := ℝ).1 (by linarith))
  exact ⟨N ^ d * n, by rw [hn, hd]; simp [pow_add, mul_assoc]⟩

theorem card_bound_pattern {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (hM0Impl : 0 ≤ M) (k : ℝ)
    (x : ∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) : |(evalEqMulPattern Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  have one (c) : |(pattern Y E r θ c x : ℝ)| ≤ (Fintype.card A : ℝ) ^ m ^ Fintype.card V *
      (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
    refine (cast_sum_abs_sum_le_sum_abs r hθ _ x).trans ((sum_le_sum fun z _ => prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun t _ => sum_apply_cast_sum hM ν (c t) _).trans_eq ?_)
    simp
  have count : (ν + 1 : ℝ) ≤ 2 ^ ν := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  have term (c) :
      |((if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0) x : ℝ)| ≤ |(pattern Y E r θ c x : ℝ)| := by
    split_ifs <;> simp
  rw [evalEqMulPattern, Finset.sum_apply, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => (term c).trans (one c)).trans ?_)
  rw [← pow_mul (2 * M), mul_comm _ ν, pow_mul, mul_pow, mul_pow, nsmul_eq_mul, mul_left_comm]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  gcongr

end integers

theorem polynomial_le_card_pattern (F : Flat) (y : V → EuclideanPlane) {β η : ℝ} (hη : 0 ≤ η) (hY : Y ≠ 0 → F.val (labelledTensor Y y) ≤ β - η)
    (hE : E ≠ 0 → F.val (labelledTensor E y) ≤ β) {k : ℝ} (h : evalEqMulPattern Y E r θ k ≠ 0) :
    F.val (labelledTensor (evalEqMulPattern Y E r θ k) fun s => nodeNodeDiteEqRight y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : LeadInlCarrier V m => nodeNodeDiteEqRight y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.infinite_place_le_log_height _ _ (fun c hc => ?_) h).trans_eq (by simp; rfl)
  split_ifs at hc ⊢ with hk
  · refine (polynomial_bound_det_eq_univ r θ y F hc).trans
      ((sum_le_sum fun t _ => polynomial_le_log_uniform_mordell_count_sharp_eq_root F.toTensorValuation y hY hE (value_ne_zero_det_eq_univ r θ hc t)).trans ?_)
    rw [sum_sub_distrib, ← sum_mul _ _ η, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (ν : ℝ)]
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    gcongr
  · exact absurd rfl hc

theorem flat_identity_pattern {U : Type} [Fintype U] [DecidableEq U] (F : Flat) (y : U → EuclideanPlane) : F.g y = Flat.vleft y := by
  rcases isEmpty_or_nonempty U with hU | hU
  · rw [TensorValuation.g, F.const _ _ fun u => hU.elim u, zero_div, Subsingleton.elim y fun _ => 0, vleft_eq_zero]
  · exact F.vleft_identity y

end ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
