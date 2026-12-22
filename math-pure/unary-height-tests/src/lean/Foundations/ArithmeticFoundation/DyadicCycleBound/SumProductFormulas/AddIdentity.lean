-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma dest_zpow_add (h : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k a) (hk : k' ≤ k) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma some_in_proof : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k 0 := ⟨0, by simp⟩

lemma some_in_proof_sum_product_formulas (h : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k a) (h' : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k b) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma some_in_proof_add_identity (h : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k a) (h' : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k b) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma zpow_add_two_ne_zero (h : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k a) (h' : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k' b) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma exacts_in_proof (p : Prop) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame 0 (adjoinEqTop p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma sum_membership_add_identity {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, AddMonoidAlgebraConditionAddMonoidAlgebraFrame k (f j)) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => some_in_proof_sum_product_formulas) some_in_proof h

lemma sum_mem_prod_add_identity (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, AddMonoidAlgebraConditionAddMonoidAlgebraFrame (k j) (f j)) :
    AddMonoidAlgebraConditionAddMonoidAlgebraFrame (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact zpow_add_two_ne_zero (h j) ih
end

lemma some_eq (p : Prop) : ev (adjoinEqTop p) = adjoinEqTop p := by
  by_cases hp : p
  · simpa [hp] using submodule_eq_z_add_monoid_algebra_sign_type 1
  · simpa [hp] using submodule_eq_z_add_monoid_algebra_sign_type 0

lemma coeff_identity_add_identity {ι : Type} (s : Finset ι) (f : ι → SubmoduleAddMonoidAlgebraFrame) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using submodule_eq_z_add_monoid_algebra_sign_type 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, search_procedure_mv_polynomial, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_over_three_symbols {K : Type} [AddCommMonoid K] (f : ThreeSymbols → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma cond_in_proof_add_identity (w : (U → Bool) → ℚ) (g : U → ThreeSymbols → ℚ) :
    ∑ st : U → ThreeSymbols, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, adjoinEqTop (v = decide (t = some false)) * g u t := fun u v => by
    rw [sum_over_three_symbols, sum_over_three_symbols]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_identity_cond_false, prod_mul_distrib, prod_identity, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_identity_bool]

lemma card_div_le_one {e : ℕ} (g : U → ThreeSymbols → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → ThreeSymbols, adjoinEqTop (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := cond_in_proof_add_identity (fun S => adjoinEqTop (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have htermImpl : ∀ S : U → Bool, |adjoinEqTop (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [value_eq_zero_convex_hull_perimeters hσ, zero_mul, abs_zero]; positivity
    rw [one_identity_equivalence_loc hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => htermImpl S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma card_in_proof_add_identity {b ζ : ℕ} (g : U → ThreeSymbols → ℚ) (hI : ∀ u, AddMonoidAlgebraConditionAddMonoidAlgebraFrame 0 (∑ t, g u t))
    (hE : ∀ u, AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-b) (g u (some false))) (hZImpl : ∀ u, AddMonoidAlgebraConditionAddMonoidAlgebraFrame ζ (g u (some true))) (st : U → ThreeSymbols)
    (hσ : σ < #{u | st u = some true}) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-b) (g u none) := fun u => by
    have := some_in_proof_add_identity (dest_zpow_add (hI u) (by omega)) (some_in_proof_sum_product_formulas (dest_zpow_add (hZImpl u) (by omega)) (hE u))
    rwa [sum_over_three_symbols, add_sub_cancel_right] at this
  have hfac : ∀ u, AddMonoidAlgebraConditionAddMonoidAlgebraFrame ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact dest_zpow_add (hZImpl u) (by simp)
  refine dest_zpow_add (sum_mem_prod_add_identity univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma add_identity_sum_product_formulas (n : Bool → ℕ) :
    (1 : ℚ) = adjoinEqTop (∀ b, n b ≤ σ) + adjoinEqTop (σ < n false) + adjoinEqTop (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
