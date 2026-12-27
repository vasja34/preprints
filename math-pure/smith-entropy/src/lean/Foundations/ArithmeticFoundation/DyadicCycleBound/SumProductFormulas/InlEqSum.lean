-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CutOutInWeight

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section
open W (F)

lemma p_iff_inl_eq_sum (p : Prop) : (adjoinEqTop p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma exists_two_exists_unique_of_exists_of (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : ThreeSymbols, ∀ c, a c = adjoinEqTop (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← p_iff_inl_eq_sum (s = some c), ← p_iff_inl_eq_sum (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma submodule_identity_inl_eq_sum (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → ThreeSymbols, (adjoinEqTop (CutOutInWeightCondition σ st) * adjoinEqTop (∀ v c, a v c = adjoinEqTop (st v = some c)) : SubmoduleAddMonoidAlgebraFrame) =
      adjoinEqTop (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exists_two_exists_unique_of_exists_of (a v) (h v)
  have e : ∀ st : V → ThreeSymbols, (∀ v c, a v c = adjoinEqTop (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (adjoinEqTop (CutOutInWeightCondition σ _))]
  rw [sum_identity_bool s fun st => adjoinEqTop (CutOutInWeightCondition σ st)]
  refine propext_exacts_eq (forall_congr' fun c => ?_)
  simp only [hs _ c, p_iff_inl_eq_sum]

lemma inl_le_prod [Fintype B] (σ : ℕ) (g : V → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (g' : V → (Bool ⊕ B → F) → SubmoduleAddMonoidAlgebraFrame)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, adjoinEqTop (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_identity_cond_false, prod_mul_distrib, prod_identity, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [submodule_identity_inl_eq_sum σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma inl_eq_sum_sum_product_formulas {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end ArithmeticProofFramework.DyadicCycleBound
