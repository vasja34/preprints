-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.ArithmeticAction
import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {J : Type} [Fintype J] {n : ℕ}

def SCondition {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma exists_s_condition_submodule {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, SCondition e fun s => c (σ c s)) ∧
      HasSubmoduleBound (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        adjoinEqTop (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let grpOverEqSpan := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => normedFieldEqNorm fun i => c (e.symm p) (grpOverEqSpan i)
  obtain ⟨L, r, h1, h2, h3⟩ := exists_submodule_submodule (n := n) grpOverEqSpan hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => normedFieldEqNorm fun i => r (grpOverEqSpan i)) k
    have := injective_in_proof (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (grpOverEqSpan.surjective.forall.2 (congrFun this))
  have h4 := submodule_in_proof_submodule (J := Bool × Fin (n + 1)) (submoduleSubmonoidEnd := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : HasSubmoduleBound _ (submoduleSortingByKeys (n := n + 1) grpOverEqSpan) := submodule_in_proof_const (submodule_card (h2.mul (h4.comp h1))) h3
  refine (submodule_gt_ring h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => propext_exacts_eq ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have a4Impl : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have ackBoundPostCarrier := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {ValuationCondition : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma SubmoduleValuationConditionConditionArithmeticAction.is_local_ring_identity [Nonempty J] (h : SubmoduleValuationConditionConditionArithmeticAction Kv s ValuationCondition φ) (k : J → Option (Fin b) → F) :
    SubmoduleValuationConditionCondition Kv s (ValuationCondition k) (φ k) :=
  HasSubmoduleBound.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [CompCondition.exists_arithmetic_abelian_heights _, CompCondition.const _])

lemma SubmoduleValuationConditionConditionArithmeticAction.sorted (h : SubmoduleValuationConditionConditionArithmeticAction Kv s ValuationCondition φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : HasSubmoduleBound s' fun x : Bool × J × Option (Fin b) → F =>
      adjoinEqTop (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    SubmoduleValuationConditionCondition Kv (card J * (b + 1) + (s' + s)) (fun c => ValuationCondition (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => CompCondition.exists_arithmetic_abelian_heights _
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
