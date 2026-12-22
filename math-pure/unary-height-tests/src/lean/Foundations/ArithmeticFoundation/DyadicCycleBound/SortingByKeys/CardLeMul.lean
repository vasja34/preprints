-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.ToLexSrc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

def LinearOrderCardConditionCardLeMul (N v h s a : ℕ) {X : Type} (P : (X → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (grpOverEqSpan : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, MvPolynomialMvPolynomialIdentity (fun p => normedFieldEqNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧ InrInlConditionSumAssocG s a (cardLeFactorial σ) P

lemma to_lex_in_proof_card_le_mul {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    LinearOrderCardConditionCardLeMul N v h (N * (5 * (h + τ) + 3)) (N * τ) (prImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ grpOverEqSpan hI hvImpl => equiv_gt_add grpOverEqSpan hI hN hvImpl

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → SubmoduleAddMonoidAlgebraFrame} {P₂ : (X₂ → F) → SubmoduleAddMonoidAlgebraFrame}

def toLexValuationSubringInProof (σ : (ValuationSubringInProof (2 ^ h + B) β × ValuationSubringToLexSrc L h Kv → F) → Equiv.Perm (ValuationSubringInProof (2 ^ h + B) β))
    (x : ToLexInProof G B β × ValuationSubringToLexSrc L h Kv → F) (y : ToLexInProof G (2 ^ h + B) β × ValuationSubringToLexSrc L h Kv) : F :=
  cardLeFactorial σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def toLexCardLeMul {W : Type} (a : ToLexInProof G B β × W → F) (z : Bd G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def toLexSortingByKeys {W : Type} (π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B)) (a : ToLexInProof G B β × W → F)
    (y : ToLexInProof G B β × W) : F := cardLeFactorial π (toLexCardLeMul a) (y.1.1, y.1.2, y.2)

lemma to_lex_in_proof_sorting_by_keys {σ : (ValuationSubringInProof (2 ^ h + B) β × ValuationSubringToLexSrc L h Kv → F) → Equiv.Perm (ValuationSubringInProof (2 ^ h + B) β)}
    (H : InrInlConditionSumAssocG s₁ a₁ (cardLeFactorial σ) P₁) :
    InrInlConditionSumAssocG ((G + 1) * s₁) ((G + 1) * a₁) (toLexValuationSubringInProof (G := G) σ) (existsCardValuationCondition (Fin (G + 1)) P₁) := by
  refine (((SubmoduleCardConditionSumAssocG.inl_mem_inr (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : ToLexInProof G B β × ValuationSubringToLexSrc L h Kv ⊕ ToLexInProof G (2 ^ h + B) β × ValuationSubringToLexSrc L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(const_in_proof_to_lex_src g i).support_eq_algebra_map Sum.inl, .exists_arithmetic_abelian_heights _]
  · simp only [existsCardValuationCondition, prod_identity, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact propext_exacts_eq ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma to_lex_in_proof_equiv {W : Type} {π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B)}
    (H : InrInlConditionSumAssocG s₂ a₂ (cardLeFactorial π) P₂) : InrInlConditionSumAssocG s₂ a₂ (toLexSortingByKeys π) P₂ := by
  refine (SubmoduleCardConditionSumAssocG.comp H (fun (x : ToLexInProof G B β × W ⊕ ToLexInProof G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .exists_arithmetic_abelian_heights _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact propext_exacts_eq ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_le_add_card_le_mul (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (ToLexInProof G B β × ValuationSubringToLexSrc L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma z_mod_card_le_mul (H₁ : LinearOrderCardConditionCardLeMul (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : LinearOrderCardConditionCardLeMul ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (ToLexInProof G B β × ValuationSubringToLexSrc L h Kv → F) → SubmoduleAddMonoidAlgebraFrame,
      SubmoduleCardConditionSumAssocG (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (existsCardValuationCondition (Fin r) (evalEqZero (existsCardValuationCondition (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, InrInlConditionCondSuccCondition (r ≤ ·.1.1) x.curry → Φ x = adjoinEqTop (InrInlCondition x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := curry_identity (I := ToLexInProof G B β) (submoduleSubmonoidEnd := Fin L × Fin h) (Kv := Kv)
    have := card_le_add_card_le_mul (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (ToLexInProof G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (ToLexInProof G B β × ValuationSubringToLexSrc L h Kv) := by
      rw [Fintype.card_prod (ToLexInProof G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (SubmoduleCardConditionSumAssocG.subring_linear_map h1 h2 fun _ => by simp [existsCardValuationCondition]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, i1_impl, i2_impl⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (ValuationSubringInProof (2 ^ h + B) β) (ValuationSubringToLexSrc L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (Bd G (2 ^ h + B)) (Fin (β + 1) × ValuationSubringToLexSrc L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := card_le_add_card_le_mul (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((to_lex_in_proof_sorting_by_keys s2).use ((to_lex_in_proof_equiv p2).use i1_impl)).elim_in_proof.log_gt_rec.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : ValuationSubringEquivPermToLexData ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => toLexValuationSubringInProof σ x (toLex (u, i), t))
        (π (toLexCardLeMul (toLexValuationSubringInProof σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (toLexCardLeMul (toLexValuationSubringInProof σ x))⟩
    exact (i2_impl (toLexSortingByKeys π (toLexValuationSubringInProof σ x)) (P.spec.2 hx)).trans (propext_exacts_eq P.spec.1)

variable {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd]

def card_le_mul_disjoint_union (f : ToLexInProof G B β → Option J) (f' : Fin L × Fin h → Option submoduleSubmonoidEnd) (x : J × (submoduleSubmonoidEnd ⊕ Kv) ⊕ Unit → F)
    (y : ToLexInProof G B β × ValuationSubringToLexSrc L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma unfold_dsimp_card_le_mul (f : ToLexInProof G B β → Option J) (f' : Fin L × Fin h → Option submoduleSubmonoidEnd) (y : ToLexInProof G B β × ValuationSubringToLexSrc L h Kv) :
    CompCondition (card_le_mul_disjoint_union f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold card_le_mul_disjoint_union
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .exists_arithmetic_abelian_heights _]
  exacts [.const _, .exists_arithmetic_abelian_heights _]

lemma elim_eq_deduction {f : ToLexInProof G B β → Option J} {f' : Fin L × Fin h → Option submoduleSubmonoidEnd} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (submoduleSubmonoidEnd ⊕ Kv) → F) : adjoinEqTop (InrInlCondition (card_le_mul_disjoint_union f f' (Sum.elim x 0)).curry) = deductionImpl x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine propext_exacts_eq ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, card_le_mul_disjoint_union, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, card_le_mul_disjoint_union]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma deduction_in_proof (H₁ : LinearOrderCardConditionCardLeMul (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : LinearOrderCardConditionCardLeMul ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hJImpl : card J ≤ (G + 1) * (B + 1) * (β + 1)) (hvImpl : card submoduleSubmonoidEnd + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    SubmoduleCardConditionSumAssocG (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (deductionImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (existsCardValuationCondition (Fin L) (evalEqZero (existsCardValuationCondition (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, i1_impl, i2_impl⟩ := z_mod_card_le_mul (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := ToLexInProof G B β) (by simpa using hJImpl)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option submoduleSubmonoidEnd) (β := Fin L × Fin h) (by simpa using hvImpl)
  refine (i1_impl.mv_polynomial_eq_algebra_map_sum_assoc_g _ (unfold_dsimp_card_le_mul (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [i2_impl _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (elim_eq_deduction (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
