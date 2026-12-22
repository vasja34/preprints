-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.BoxEmpty

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def SubmoduleCardConditionSumAssocG (s a : ℕ) (f : (ι → F) → SubmoduleAddMonoidAlgebraFrame) (g : (κ → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ SubmoduleValCondition s L ∧
    (∀ x, SignTypeExactsCondition (L x)) ∧ (∀ k, CompCondition (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def InrInlConditionSumAssocG (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  SubmoduleCardConditionSumAssocG s a (fun x : ι ⊕ μ → F => adjoinEqTop ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def evalEqZero (f : (ι → F) → SubmoduleAddMonoidAlgebraFrame) (g : (κ → F) → SubmoduleAddMonoidAlgebraFrame) (x : ι ⊕ κ → F) : SubmoduleAddMonoidAlgebraFrame :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def existsCardValuationCondition (Q : Type) [Fintype Q] (f : (ι → F) → SubmoduleAddMonoidAlgebraFrame) (x : Q × ι → F) : SubmoduleAddMonoidAlgebraFrame := ∏ q, f fun i => x (q, i)

lemma own_gt {f : (κ → F) → F} (hf : CompCondition f) {r : (ι → F) → κ → F} (hr : ∀ k, CompCondition (r · k)) :
    CompCondition fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace SubmoduleCardConditionSumAssocG
variable {f f' : (ι → F) → SubmoduleAddMonoidAlgebraFrame} {g : (κ → F) → SubmoduleAddMonoidAlgebraFrame} {g' : (κ' → F) → SubmoduleAddMonoidAlgebraFrame}

lemma mono (H : SubmoduleCardConditionSumAssocG s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : SubmoduleCardConditionSumAssocG s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, submodule_in_proof_arg_comp p h1, o⟩

lemma congr (H : SubmoduleCardConditionSumAssocG s a f g) (e : ∀ x, f' x = f x) : SubmoduleCardConditionSumAssocG s a f' g := by rwa [funext e]

lemma subring_linear_map [IsEmpty κ] (H : SubmoduleValCondition s f) (hf : ∀ x, SignTypeExactsCondition (f x)) (hg : ∀ y, g y = 1) : SubmoduleCardConditionSumAssocG s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, submodule_gt_ring H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : SubmoduleCardConditionSumAssocG s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, CompCondition (ρ · i)) :
    SubmoduleCardConditionSumAssocG s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, CompCondition fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).support_eq_algebra_map Sum.inl, .exists_arithmetic_abelian_heights _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => own_gt (l k) hl, fun x => e _⟩

lemma target (H : SubmoduleCardConditionSumAssocG s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, CompCondition (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    SubmoduleCardConditionSumAssocG s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => own_gt (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : SubmoduleCardConditionSumAssocG s a f g) (H' : SubmoduleCardConditionSumAssocG s' a' f' g') :
    SubmoduleCardConditionSumAssocG (s + s') (a + a') (fun x => f x * f' x) (evalEqZero g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', leAddSelf, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (submodule_gt_ring p (Sum.map id .inl)).mul (submodule_gt_ring p' (Sum.map id .inr)),
    fun _ => (sg _).mul (leAddSelf _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).support_eq_algebra_map _, (l' k).support_eq_algebra_map _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [inl_eq_sum]
  simp only [e x, e' x, sum_mul_sum, e1, e2, evalEqZero, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma mpr_in_proof [Fintype μ] {f : (ι ⊕ μ → F) → SubmoduleAddMonoidAlgebraFrame} (H : SubmoduleCardConditionSumAssocG s a f g) :
    SubmoduleCardConditionSumAssocG s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    submodule_gt_ring p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).support_eq_algebra_map _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [inl_eq_sum]
  simp only [e1, e]

lemma inl_mem_inr (Q : Type) [Fintype Q] (H : SubmoduleCardConditionSumAssocG s a f g) : SubmoduleCardConditionSumAssocG (card Q * s) (card Q * a) (existsCardValuationCondition Q f) (existsCardValuationCondition Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, submodule_gt_prod fun q : Q => submodule_gt_ring p (Sum.map (q, ·) (q, ·)),
    fun _ => SignTypeExactsCondition.inl_mem_inr fun _ => sg _, fun k => (l k.2).support_eq_algebra_map _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [existsCardValuationCondition, e, e1, ← prod_mul_distrib, ← sum_identity_cond_false, ← sum_identity_tactic_sign_type]

lemma prod_gt_sum_assoc_g (T : ℕ) (H : SubmoduleCardConditionSumAssocG s a f g) :
    SubmoduleCardConditionBoxEmpty s 0 a (fun x : BinaryVector T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, StarCastGtCondition.det_log p, fun _ => SignTypeExactsCondition.inl_mem_inr fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_identity_cond_false]

lemma mv_polynomial_eq_algebra_map_sum_assoc_g (H : SubmoduleCardConditionSumAssocG s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, CompCondition (ρ · i)) :
    SubmoduleCardConditionSumAssocG (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : CompCondition fun x : ι' ⊕ Unit → F => x (.inr ()) := .exists_arithmetic_abelian_heights _
  have Z : SubmoduleCardConditionSumAssocG 1 0 (fun x : ι' ⊕ Unit → F => adjoinEqTop (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    subring_linear_map (submodule_gt_arg_comp v v v fun a _ _ => a = 0) (fun _ => SignTypeExactsCondition.adjoin_eq_top _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).mpr_in_proof.target (fun y k => y (.inr k)) (fun _ => .exists_arithmetic_abelian_heights _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_identity_bool]

lemma elim_in_proof {realSValid : Type} {g'' : (realSValid → F) → SubmoduleAddMonoidAlgebraFrame} (H : SubmoduleCardConditionSumAssocG s a f (evalEqZero g (evalEqZero g' g''))) :
    SubmoduleCardConditionSumAssocG s a f (evalEqZero (evalEqZero g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .exists_arithmetic_abelian_heights _) fun _ => (mul_assoc ..).symm

lemma log_gt_rec {r : ℕ} (H : SubmoduleCardConditionSumAssocG s a f (evalEqZero g (existsCardValuationCondition (Fin r) g))) : SubmoduleCardConditionSumAssocG s a f (existsCardValuationCondition (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .exists_arithmetic_abelian_heights _) fun y => by
    simp only [evalEqZero, existsCardValuationCondition, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end SubmoduleCardConditionSumAssocG

lemma InrInlConditionSumAssocG.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → SubmoduleAddMonoidAlgebraFrame} {g : (κ → F) → SubmoduleAddMonoidAlgebraFrame} {g' : (κ' → F) → SubmoduleAddMonoidAlgebraFrame}
    (H : InrInlConditionSumAssocG s a φ g) (H' : SubmoduleCardConditionSumAssocG s' a' f g') :
    SubmoduleCardConditionSumAssocG (s + s') (card μ + (a + a')) (fun x => f (φ x)) (evalEqZero g g') :=
  (SubmoduleCardConditionSumAssocG.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .exists_arithmetic_abelian_heights _)).mpr_in_proof.congr
    fun x => (sum_identity_bool (φ x) f).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
