-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ValLeftNeZeroOfMul

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val] {D i x w s : ℕ} {p : AddMonoidAlgebraData}

abbrev MatrixSubmoduleGoodFailData (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (AddSubgroupInProof x w → F) → (AddSubgroupInProof c w → F) →
  (AddSubgroupInProof (x + 1 - c) w → F) → SubmoduleAddMonoidAlgebraFrame

def hat (P : MatrixSubmoduleGoodFailData x w) (c : Fin (x + 1)) (X : Fin 4 → AddSubgroupInProof x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure SubalgebraExtendSupp (D i : ℕ) (p : AddMonoidAlgebraData) (x w s : ℕ) where
  P : MatrixSubmoduleGoodFailData x w
  G : Bool → (Fin 4 → AddSubgroupInProof x w → F) → SubmoduleAddMonoidAlgebraFrame
  addSubgroupIsDisjointFromCenters : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → AddSubgroupInProof x w → F}
    {f : (ι → F) → AddSubgroupInProof c w → F} {t : (ι → F) → AddSubgroupInProof (x + 1 - c) w → F},
    (∀ k, CompCondition (θ · k)) → (∀ k, CompCondition (X · k)) → (∀ k, CompCondition (f · k)) → (∀ k, CompCondition (t · k)) →
    SubgroupValLeftNeZeroOfMul D i s fun z => P c v (θ z) (X z) (f z) (t z)
  hSubmoduleGtExtendSupp : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → AddSubgroupInProof x w → F}, (∀ v k, CompCondition (X · v k)) → HasSubmoduleBound s fun z => G b (X z)
  hPowBoundExtendSupp : ∀ b X, idealEqLog D (G b X) ≤ 2 ^ (2 * s)
  triImpl : ∀ X, ConstVarSaturationData D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma SubalgebraExtendSupp.subgroup_gt (S : SubalgebraExtendSupp D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → AddSubgroupInProof x w → F}
    (h : ∀ v k, CompCondition (X · v k)) : SubgroupValLeftNeZeroOfMul D i s fun z => S.G b (X z) :=
  ⟨S.hSubmoduleGtExtendSupp b h, fun z => ⟨(S.triImpl (X z)).ep_impl (some b), S.hPowBoundExtendSupp ..⟩⟩

lemma support_eq_p {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → SubmoduleAddMonoidAlgebraFrame)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← extend_identity]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [one_identity_equivalence_loc (h y q), one_mul]

lemma sum_eq_extend_extend_supp {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → SubmoduleAddMonoidAlgebraFrame) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → SubmoduleAddMonoidAlgebraFrame}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (support_eq_p e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (support_eq_p e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (support_eq_p e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => support_eq_p e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma sum_identity_extend_supp {α : Type} [Fintype α] (H : α → α → α → α → SubmoduleAddMonoidAlgebraFrame) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : AddSubgroupInProof c w ↪ AddSubgroupInProof (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def differentiableAtGtIntegral (c : Fin (x + 1)) : AddSubgroupInProof (x + 1 - c) w ↪ AddSubgroupInProof (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma q_identity_extend_supp {c : Fin (x + 1)} {q : AddSubgroupInProof (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma q_identity_equality_gadgets {c : Fin (x + 1)} {q : AddSubgroupInProof (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, differentiableAtGtIntegral c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma extend_gt {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, CompCondition (f · k)) (b) :
    CompCondition fun z => Function.extend e (f z) 0 b := CompCondition.dite_true_dite_false_gt (fun _ => hf _) fun _ => .const _

theorem subalgebra_in_proof_extend_supp (h : ArithmeticAbelianHeightsValCondition D i p x w s) : Nonempty (SubalgebraExtendSupp D i p x w s) := by
  obtain ⟨A, G, hA, hG, hAuxBnd, realAevalIff, -, supp, triImpl⟩ := h
  let A' := fun c v θ X (f t : AddSubgroupInProof (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt q_identity_extend_supp hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, differentiableAtGtIntegral c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt q_identity_equality_gadgets hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (differentiableAtGtIntegral c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => SubgroupValLeftNeZeroOfMul.comp ⟨hA c v, hAuxBnd c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => realAevalIff b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, extend_gt _ h3 k, extend_gt _ h4 k]
  have := triImpl fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → AddSubgroupInProof (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (condValCondition v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × AddSubgroupInProof (x + 1) w => u (condValCondition v q.1) q.2) =
        fun q => cond q.1 (u (condValCondition v true)) (u (condValCondition v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [sum_identity_extend_supp fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    sum_eq_extend_extend_supp (lo c) (differentiableAtGtIntegral c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
