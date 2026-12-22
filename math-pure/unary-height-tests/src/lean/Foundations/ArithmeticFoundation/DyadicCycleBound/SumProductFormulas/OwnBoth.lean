-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

def SubmoduleOwnBoth [Val] (frameInProof : Frame) (i c : ℕ) (p : AddBoxData) [Fintype ι] (f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame)
    (g : (BinaryVector T → κ → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryVector T → ι ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    ArgCondition p.s p.α L ∧ (∀ x, idealEqLog frameInProof.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.ep_impl) (L x)) ∧ (∀ k, CompCondition (r · k)) ∧
    ∀ h, SubmoduleSpanConditionNormFlags frameInProof h i p.ep_impl c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : BinaryVector T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma own_gt {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : CompCondition φ) (hr : ∀ k, CompCondition (r · k)) :
    CompCondition fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma pow_bound_in_proof_own_both {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (BinaryVector T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (BinaryVector T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_le_pow_own_both {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (BinaryVector T → A → F) → SubmoduleAddMonoidAlgebraFrame}
    (hw : ∀ u, idealEqLog D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, idealEqLog D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sum_le_pow_index (pow_bound_in_proof_own_both h) hw

private lemma pow_bound_in_proof_sum_product_formulas {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma SubmoduleSpanConditionNormFlags.frame_gt_sum_own_both {frameInProof : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → SubmoduleAddMonoidAlgebraFrame} (H : SubmoduleSpanConditionNormFlags frameInProof h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → SubmoduleAddMonoidAlgebraFrame)
    (r : Z' → A → Z) (he : ∀ z y, CoeffSupportCondition 0 i (M z y)) (hn : ∀ z, ∑ y, idealEqLog frameInProof.D (M z y) ≤ 2 ^ m) :
    SubmoduleSpanConditionNormFlags frameInProof h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.comap_algebra_map (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).frame_gt
    (Equiv.punitProd Unit).symm

private lemma Box.mono_eq_submodule [Val] [Fintype ι] {frameInProof : Frame} {h i : ℕ} {p q : AddBoxData} {f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}
    (H : Box frameInProof h i p f) (h0 : p.ep_impl = q.ep_impl) (e : p.Le q) : Box frameInProof h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3Impl, e4⟩ := e
  refine ⟨S, _, B, hS.trans e4, hB.mono e2 e3Impl fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_bound_in_proof_sum_product_formulas e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {frameInProof : Frame} {i c c' s α a : ℕ} {p q : AddBoxData}
  {f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} {g : (BinaryVector T → κ → F) → SubmoduleAddMonoidAlgebraFrame} {k : (BinaryVector T → κ' → F) → SubmoduleAddMonoidAlgebraFrame}
lemma SubmoduleOwnBoth.mono (H : SubmoduleOwnBoth frameInProof i c p f g) (hc : c' ≤ c) (h0 : p.ep_impl = q.ep_impl) (h : p.Le q) : SubmoduleOwnBoth frameInProof i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, e3Impl, e4⟩ := h
  exact ⟨A, _, L, r, hA.trans e4, hL.mono e2 e3Impl fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_bound_in_proof_sum_product_formulas e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma SubmoduleOwnBoth.subring_linear_map (H : SubmoduleCardConditionBoxEmpty s α a f g) : SubmoduleOwnBoth frameInProof i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, StarCastGtCondition.lift' (V := Val.aevalEqZeroSValid) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).filter_le_b, (hs x).ep_impl⟩, hr,
    fun h => (SubmoduleSpanConditionNormFlags.refl_impl _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma SubmoduleOwnBoth.trans (H : SubmoduleOwnBoth frameInProof i c p f g) (H' : SubmoduleOwnBoth frameInProof (i + p.ep_impl) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    SubmoduleOwnBoth frameInProof i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have hElimIdentitySumProductFormulas z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have hElimIdentityOwnBoth z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, hElimIdentitySumProductFormulas, Sum.elim_inr]
  have hByIdentityOwnBoth : ∀ j, CompCondition (snd · j) := by
    rintro (j | j)
    exacts [(hr j).support_eq_algebra_map _, .exists_arithmetic_abelian_heights _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.support_eq_algebra_map _).mul (hL'.comp snd hByIdentityOwnBoth), fun x => ⟨?_, ?_⟩, fun j => own_gt (hr' j) hByIdentityOwnBoth, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (mul_le_pow_index (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show CoeffSupportCondition 0 (i + (p.ep_impl + q.ep_impl)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).frame_gt_sum_own_both
      (fun (z : BinaryVector T → ι → F) (u : BinaryVector T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_le_pow_own_both hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [elim_gt_sum_product_formulas, hElimIdentitySumProductFormulas, hElimIdentityOwnBoth, mul_sum, mul_assoc]

lemma SubmoduleOwnBoth.both (H : SubmoduleOwnBoth frameInProof i c p f g) (hk : ∀ x, SignTypeExactsCondition (k x)) : SubmoduleOwnBoth frameInProof i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have hOwnEqElim z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.support_eq_algebra_map _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.exists_arithmetic_abelian_heights _, (hr j).support_eq_algebra_map _]
  · have comapSubmodulePolynomialEndomorphisms := SubmoduleSpanConditionNormFlags.frame_gt_sum_own_both (c := c) (m := 0) (hR h)
      (fun (z : BinaryVector T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).ep_impl) fun z => by simpa using (hk _).filter_le_b
    refine comapSubmodulePolynomialEndomorphisms.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [DyadicCycleBound.both, Fintype.sum_unique]
    · simp only [DyadicCycleBound.both, Fintype.sum_unique, hOwnEqElim, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma card_submodule_own_both (𝓛 : MatrixSubmoduleSrcData) (Φ : (BinaryVector 𝓛.T → 𝓛.TwoNegCondition × 𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) :
    SubmoduleCardConditionBoxEmpty (card 𝓛.TwoNegCondition * card 𝓛.submoduleMatchingTransfer * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.TwoNegCondition * card 𝓛.submoduleMatchingTransfer * 2 ^ (𝓛.l + 1)) (𝓛.oneLeValuation Φ)
      (both (submoduleBoth (J := 𝓛.ValuationSubringValuationCondition) (submoduleSubmonoidEnd := 𝓛.SubmoduleSubmonoidEnd) (Kv := BinaryVector (𝓛.l + 1))) Φ) := by
  let A := (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1)
  have hA : card A = card 𝓛.TwoNegCondition * card 𝓛.submoduleMatchingTransfer * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, adjoinEqTop (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.elimExtend (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => SignTypeExactsCondition.inl_mem_inr fun g => SignTypeExactsCondition.adjoin_eq_top _, ?_, fun x => ?_⟩
  · let _ := Val.aevalEqZeroSValid
    have v (j : 𝓛.SubmonoidEndCenterInvariant ⊕ A) : CompCondition fun x : 𝓛.SubmonoidEndCenterInvariant ⊕ A → F => x j := .exists_arithmetic_abelian_heights j
    exact StarCastGtCondition.det_log (submodule_in_proof_arg_comp (submodule_gt fun a : A => submodule_gt_arg_comp (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .exists_arithmetic_abelian_heights _
  · simp only [MatrixSubmoduleSrcData.oneLeValuation, both, submoduleBoth, prod_identity, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def MidSubmonoidEndCondition [Val] (frameInProof : Frame) (𝓛 : MatrixSubmoduleSrcData) (E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (h i₁ k₁ c m i₂ r : ℕ) (p : AddBoxData) : Prop :=
  ∃ mid : (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant → F) → SubmoduleAddMonoidAlgebraFrame,
    SubmoduleSpanConditionNormFlags frameInProof h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.oneLeValuation (submodulePrImpl E) z) (fun z _ _ => mid z) ∧
    (∀ x, idealEqLog frameInProof.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ CoeffSupportCondition 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.ep_impl ≤ r → Box frameInProof h i p mid

theorem frame_in_proof_own_both [Val] {frameInProof : Frame} {𝓛 : MatrixSubmoduleSrcData} {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} [Fintype κ] {g : (BinaryVector 𝓛.T → κ → F) → SubmoduleAddMonoidAlgebraFrame}
    {h i₁ c i₂ r : ℕ} {p q : AddBoxData} (H : SubmoduleOwnBoth frameInProof i₁ c p (𝓛.oneLeValuation (submodulePrImpl E)) g) (hg : ∀ x, SignTypeExactsCondition (g x))
    (hi : i₁ + p.ep_impl ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.ep_impl ≤ r → Box frameInProof h i q g) :
    MidSubmonoidEndCondition frameInProof 𝓛 E h i₁ p.ep_impl c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(sum_bound_sum_product_formulas _ _).trans (sum_le_pow_own_both hA fun u => ?_), CoeffSupportCondition.mpr_in_proof fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact mul_le_card.trans ((mul_le_of_le_one_right (value_nonneg _ _) (hg _).filter_le_b).trans (hn _).1)
  · exact (hn _).2.mul (hg _).ep_impl
  let own (x : (𝓛.SubmonoidEndCenterInvariant ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.SubmonoidEndCenterInvariant ⊕ A) : F := x (j.map .inl id)
  have hOwnEqElimOwnBoth z a b u g : own (Sum.elim (algebraicIndependentAlgebraic (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.primes_enn_real_le_x (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).support_eq_algebra_map _) (hL.support_eq_algebra_map _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (SubmoduleSpanConditionNormFlags.refl_impl _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).mono_eq_submodule (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [hOwnEqElimOwnBoth, one_identity_equivalence_loc (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma submodule_in_proof_own_both {Q submoduleValuationCondition : Type} [Fintype Q] {t : ℕ} (E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) :
    SubmoduleCardConditionBoxEmpty 0 0 0 (submodulePrImpl (T := T) (J := Q × BinaryVector t) E)
      (submodulePrImpl (J := Q) fun x : BinaryVector t × submoduleValuationCondition → F => ∏ g, E fun k => x (g, k)) := by
  convert SubmoduleCardConditionBoxEmpty.comp (T := T) (g := submodulePrImpl (J := Q) fun x : BinaryVector t × submoduleValuationCondition → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × BinaryVector t) × submoduleValuationCondition → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .exists_arithmetic_abelian_heights _) using 2 with x
  simp only [submodulePrImpl, Fintype.prod_prod_type]

end
end ArithmeticProofFramework.DyadicCycleBound
