-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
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

variable {I I' submoduleSubmonoidEnd Kv : Type} {n : ℕ}

def InrInlCondition (X : I → submoduleSubmonoidEnd ⊕ Option Kv → F) : Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)

def InrInlConditionCondSuccCondition [LT I] (T : submoduleSubmonoidEnd → Prop) (X : I → submoduleSubmonoidEnd ⊕ Option Kv → F) : Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def algebraMapMemEval (X : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F)

lemma value_eq_zero_cond_succ_condition : algebraMapMemEval X 0 = 0 := rfl
lemma succ_identity_cond_succ_condition (p : Fin n) :
    algebraMapMemEval X p.succ = if X p.succ (.inr none) = 1 then p.succ else algebraMapMemEval X p.castSucc := rfl

lemma inr_eq_one_cond_succ_condition (q : Fin (n + 1)) :
    algebraMapMemEval X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ algebraMapMemEval X q ∧ X (algebraMapMemEval X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [value_eq_zero_cond_succ_condition]
  | succ q ih =>
    rw [succ_identity_cond_succ_condition]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩

def CondSuccCondition : Prop := ∀ p : Fin n, InrInlCondition fun c : Bool => X (cond c p.succ (algebraMapMemEval X p.castSucc))

lemma gen_iff (c : InrInlConditionCondSuccCondition (fun _ => True) X) : CondSuccCondition X ↔ InrInlCondition X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l : p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (inr_eq_one_cond_succ_condition X _).2 p (Fin.le_castSucc_iff.2 l) a
  have f3Impl := (inr_eq_one_cond_succ_condition X _).1.trans_lt q.castSucc_lt_succ
  have g : ∀ j, X p (.inl j) = X (algebraMapMemEval X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e f3Impl a f2 b (fun j _ => t j) j trivial
  exact (ih _ f3Impl f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)

lemma succ_eq_cast_succ (U : Fin (n + 1) → submoduleSubmonoidEnd ⊕ Option Kv → F) : (∀ p, U p = X (algebraMapMemEval X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, value_eq_zero_cond_succ_condition, succ_identity_cond_succ_condition], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [succ_identity_cond_succ_condition]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

lemma card_gt_cond_succ_condition {ι : Type} (u : Bool → submoduleSubmonoidEnd ⊕ Option Kv → ι) :
    SubmoduleValCondition (10 ^ 6 * (card submoduleSubmonoidEnd + card Kv + 2)) fun x => adjoinEqTop (InrInlCondition fun c i => x (u c i)) :=
  submodule_in_proof_const (submodule_in_proof_arg_comp (act_out_matrix _ _ _ _ (.exists_arithmetic_abelian_heights (u true (.inr none))) (act_out_matrix _ _ _ _ (.exists_arithmetic_abelian_heights (u false (.inr none)))
    (submodule_gt_ring (submodule_card_submodule (σ := 1) (by simp)) fun y : Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [InrInlCondition, deductionImpl, *]

lemma curry_gt : SubmoduleValCondition (10 ^ 7 * ((n + 1) * (card submoduleSubmonoidEnd + card Kv + 1)))
    fun x : Fin (n + 1) × (submoduleSubmonoidEnd ⊕ Option Kv) → F => adjoinEqTop (CondSuccCondition x.curry) := by
  let V := Fin (n + 1) × (submoduleSubmonoidEnd ⊕ Option Kv)
  have x : ∀ p i, CompCondition fun z : V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .exists_arithmetic_abelian_heights _
  have u : ∀ p i, CompCondition fun z : V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .exists_arithmetic_abelian_heights _
  have start := submodule_gt_lie_subalgebra_lie_span (u 0) (x 0)
  have step := submodule_gt fun p : Fin n => submodule_gt fun i => submodule_gt_host
    (submodule_gt_arg_comp (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (submodule_gt_arg_comp (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := submodule_gt fun p : Fin n =>
    card_gt_cond_succ_condition (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_host start step) test) (fun x y => x (algebraMapMemEval x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e : (u = fun y => x (algebraMapMemEval x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (algebraMapMemEval x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (succ_eq_cast_succ ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl

lemma curry_identity [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (submoduleSubmonoidEnd ⊕ Option Kv) → F) → SubmoduleAddMonoidAlgebraFrame,
    SubmoduleValCondition (10 ^ 7 * (card I * (card submoduleSubmonoidEnd + card Kv + 1))) Φ ∧ (∀ x, SignTypeExactsCondition (Φ x)) ∧
    ∀ x, InrInlConditionCondSuccCondition (fun _ => True) x.curry → Φ x = adjoinEqTop (InrInlCondition x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, submodule_in_proof_arg_comp (submodule_gt_ring (curry_gt (n := n)) (Prod.map o id)) (by rw [e]), fun _ => SignTypeExactsCondition.adjoin_eq_top _,
    fun x c => propext_exacts_eq ?_⟩
  refine (gen_iff _ fun p q u l1 l2_impl => c _ _ _ (o.strictMono l1) (o.strictMono l2_impl)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
