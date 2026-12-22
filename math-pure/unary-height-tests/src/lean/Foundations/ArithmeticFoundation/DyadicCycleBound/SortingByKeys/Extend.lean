-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.BoxEmpty
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {ι κ A G Q J J' submoduleSubmonoidEnd powLtPowIffRight Kv : Type} {T s : ℕ}

lemma prod_identity_eq {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : prImpl y' = prImpl y := by
  refine (prod_identity_deduction (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def extendSortingByKeys (e : J → J') (e' : submoduleSubmonoidEnd → powLtPowIffRight) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : J' × ((Bool ⊕ powLtPowIffRight) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : submoduleSubmonoidEnd → powLtPowIffRight} {y y' : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F}
lemma extend_identity_extend (he : e.Injective) (heImpl : e'.Injective) (j t) :
    extendSortingByKeys e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap heImpl).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma j_identity_extend {j} (h : extendSortingByKeys e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [extendSortingByKeys, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma extend_iff_inl (he : e.Injective) (heImpl : e'.Injective) (i j) :
    (∀ k, extendSortingByKeys e e' y (e i, .inl (.inr k)) = extendSortingByKeys e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extend_identity_extend he heImpl i (.inl (.inr k))).symm.trans ((h _).trans (extend_identity_extend he heImpl j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (extend_identity_extend he heImpl i (.inl (.inr t))).trans ((h _).trans (extend_identity_extend he heImpl j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) i, extendSortingByKeys e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma inr_det_log {f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} {g : (BinaryVector T → κ → F) → SubmoduleAddMonoidAlgebraFrame} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, CompCondition (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : SubmoduleCardConditionBoxEmpty 1 0 1 f g := by
  have z : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := .exists_arithmetic_abelian_heights _
  refine ⟨Unit, inferInstance, _, r, by simp, StarCastGtCondition.det_log (submodule_gt_arg_comp z z z fun a _ _ => a = 0),
    fun x => SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.adjoin_eq_top _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_identity_bool (0 : BinaryVector T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_identity]
  exact congrArg (· * _) (propext_exacts_eq (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype submoduleSubmonoidEnd] [Fintype powLtPowIffRight]

lemma embedding_nonempty_of_card_le_extend (hJImpl : card J ≤ card J') (hK : card submoduleSubmonoidEnd ≤ card powLtPowIffRight) :
    SubmoduleCardConditionBoxEmpty 1 0 1 (submoduleSparseCompaction (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleSparseCompaction (Q := Q) (J := J') (submoduleSubmonoidEnd := powLtPowIffRight) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJImpl
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine inr_det_log (fun x p => extendSortingByKeys e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => extend_gt _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (prod_identity_eq (y' := extendSortingByKeys e e' fun o => x g (q, o)) e.injective (fun j => j_identity_extend) ?_ ?_ ?_).symm
  · exact fun j b => extend_identity_extend e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => extend_identity_extend e.injective e'.injective j (.inr k)
  · exact extend_iff_inl e.injective e'.injective

lemma embedding_nonempty_of_card_le_sorting_by_keys (hJImpl : card J ≤ card J') :
    SubmoduleCardConditionBoxEmpty 1 0 1 (submoduleBoth (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) (submoduleBoth (J := J') (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJImpl
  have he := e.injective
  have hi : Function.Injective (id : submoduleSubmonoidEnd → submoduleSubmonoidEnd) := Function.injective_id
  refine inr_det_log (fun x => extendSortingByKeys e id fun o => x (.inl o)) (fun p => extend_gt _ _ _) fun x => ?_
  refine (prod_identity_eq (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := j_identity_extend a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => extend_identity_extend he hi j.2 (.inl (.inl b))
  · exact fun j k => extend_identity_extend he hi j.2 (.inr k)
  · exact fun i j => extend_iff_inl (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma prod_gt_extend [Fintype A] [Fintype G] {f : (ι → F) → SubmoduleAddMonoidAlgebraFrame} {g : (κ → F) → SubmoduleAddMonoidAlgebraFrame} {L : (ι ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : HasSubmoduleBound s L) (sg : ∀ x, SignTypeExactsCondition (L x)) (hr : ∀ n k, CompCondition (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    SubmoduleCardConditionBoxEmpty (card Q * s) 0 (card Q * card A) (fun x : BinaryVector T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : BinaryVector T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    StarCastGtCondition.det_log (submodule_gt_prod fun q => submodule_gt_ring hL (res q)), fun x => SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.inl_mem_inr fun _ => sg _,
    fun p => (hr _ _).support_eq_algebra_map _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : BinaryVector T → Q → (A → F) → SubmoduleAddMonoidAlgebraFrame := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_identity_cond_false fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_identity_cond_false (Ψ h)).symm.trans (sum_identity_tactic_sign_type fun u => ∏ q, Ψ h q (u q)).symm

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
