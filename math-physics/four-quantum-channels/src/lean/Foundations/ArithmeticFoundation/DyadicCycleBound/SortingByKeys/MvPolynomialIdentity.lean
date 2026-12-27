-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.SumAssocG
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.Submodule
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {I J J' submoduleSubmonoidEnd Kv tupleMvPolynomialIdentity : Type}

def MvPolynomialMvPolynomialIdentity [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def cardLeFactorial (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def mv_polynomial_identity_sign_type_acc (e : J → J') (f : tupleMvPolynomialIdentity → Kv) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) (p : J' × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleMvPolynomialIdentity)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma const_in_proof_mv_polynomial_identity [Nonempty J] (e : J → J') (f : tupleMvPolynomialIdentity → Kv) (p : J' × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleMvPolynomialIdentity)) : CompCondition (mv_polynomial_identity_sign_type_acc e f · p) :=
  CompCondition.dite_true_dite_false_gt (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _

lemma dite_eq_left_eq_mv_polynomial_identity {e : J → J'} (he : e.Injective) (f : tupleMvPolynomialIdentity → Kv) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) (j k) :
    mv_polynomial_identity_sign_type_acc e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [mv_polynomial_identity_sign_type_acc, dite_eq_left o, he o.choose_spec]

lemma map_inl_map_inr_eq {e : J → J'} (he : e.Injective) {f : tupleMvPolynomialIdentity → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) :
    prImpl y = prImpl (mv_polynomial_identity_sign_type_acc e f y) := by
  have h1 : prImpl y = prImpl fun p : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleMvPolynomialIdentity) => y (p.1, p.2.map id f) := by
    simp only [prImpl, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, prod_identity_deduction (K := Unit) (fun _ (p : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleMvPolynomialIdentity)) => y (p.1, p.2.map id f)) (mv_polynomial_identity_sign_type_acc e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (dite_eq_left_eq_mv_polynomial_identity he ..).symm.trans hj, rfl⟩
    · simp [mv_polynomial_identity_sign_type_acc, o] at hj
  · intro _ i _
    simp only [dite_eq_left_eq_mv_polynomial_identity he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma embedding_nonempty_of_card_le_mv_polynomial_identity [Nonempty Kv] (grpOverEqSpan : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (hvImpl : card Kv ≤ v) :
    SubmoduleCardConditionSumAssocG (N * (5 * (h + τ) + 3)) (N * τ) (submoduleSortingByKeys (n := n + 1) grpOverEqSpan) (prImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := exists_submodule_sorting_by_keys grpOverEqSpan (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using hvImpl)
  refine SubmoduleCardConditionSumAssocG.target ⟨_, inferInstance, L, r, ?_, submodule_in_proof_arg_comp h2 ?_, h3, h1, h4⟩ _ (const_in_proof_mv_polynomial_identity e _)
    (map_inl_map_inr_eq e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma equiv_gt_add [Nonempty I] [Nonempty Kv] (grpOverEqSpan : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (hvImpl : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, MvPolynomialMvPolynomialIdentity (fun p => normedFieldEqNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧
      InrInlConditionSumAssocG (N * (5 * (h + τ) + 3)) (N * τ) (cardLeFactorial σ) (prImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (lt_of_le_of_ne (b l.le c) (fun e => l.ne ((Tuple.sort (fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b))).injective e)))⟩
  · refine ((embedding_nonempty_of_card_le_mv_polynomial_identity grpOverEqSpan (e.symm.trans_le hI) hN hvImpl).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .exists_arithmetic_abelian_heights _).congr fun x => propext_exacts_eq ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [cardLeFactorial]

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
