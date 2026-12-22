-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.SubIsClosedIInter

@[expose] public section

namespace hPowIdentitySumsOverCutAndInteriorCoordinates
open Finset MulUnusedSectionVarsTheory


open Classical
noncomputable section
scoped instance (priority := 100000) instFintypeZMod {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def MvPolynomialInlCarrier (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma MvPolynomialInlCarrier.mono {φ : (Λ → W) → α} (h : MvPolynomialInlCarrier A φ) (hA : A ≤ A') : MvPolynomialInlCarrier A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma MvPolynomialInlCarrier.subring_linear_map [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    MvPolynomialInlCarrier A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma MvPolynomialInlCarrier.ack_membership (i : Λ) (ψ : W → α) : MvPolynomialInlCarrier 1 fun x => ψ (x i) :=
  MvPolynomialInlCarrier.subring_linear_map (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma MvPolynomialInlCarrier.star_identity {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : MvPolynomialInlCarrier A φ) (h' : MvPolynomialInlCarrier A' ψ)
    (g : α → β → γ) : MvPolynomialInlCarrier (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, k1Impl, k2Impl⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      k2Impl x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma MvPolynomialInlCarrier.const (a : α) : MvPolynomialInlCarrier A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma MvPolynomialInlCarrier.exists_arithmetic_abelian_heights (i : Λ) : MvPolynomialInlCarrier 1 fun x : Λ → W => x i := MvPolynomialInlCarrier.ack_membership i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma pow_bound_in_proof_inst_fintype_priority (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma add_le_pow_inst_fintype_priority {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := pow_bound_in_proof_inst_fintype_priority (z := z) (c.le_add_right c'); have := pow_bound_in_proof_inst_fintype_priority (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma cast_matrix_inst_fintype_priority {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma a_le_pow_inst_fintype_priority (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def SubringIsomorphic (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma SubringIsomorphic.coeff_eq_support (ι : Type) [Fintype ι] : SubringIsomorphic z (Fintype.card ι) ι := a_le_pow_inst_fintype_priority _
lemma SubringIsomorphic.fin : SubringIsomorphic z 1 (Fin z) := by simp [SubringIsomorphic]
lemma SubringIsomorphic.inl_mem_inr [Fintype ι] [Fintype α] (h : SubringIsomorphic z c ι) (h' : SubringIsomorphic z c' α) : SubringIsomorphic z (c + c') (ι × α) := by
  simpa [SubringIsomorphic] using cast_matrix_inst_fintype_priority h h'
lemma SubringIsomorphic.mpr_in_proof [Fintype ι] [Fintype α] (h : SubringIsomorphic z c ι) (h' : SubringIsomorphic z c' α) :
    SubringIsomorphic z (c + c' + 1) (ι ⊕ α) := by simpa [SubringIsomorphic] using add_le_pow_inst_fintype_priority h h'
lemma SubringIsomorphic.mono [Fintype ι] (h : SubringIsomorphic z c ι) (h' : c ≤ c') : SubringIsomorphic z c' ι := le_trans h (pow_bound_in_proof_inst_fintype_priority h')

end
end hPowIdentitySumsOverCutAndInteriorCoordinates
