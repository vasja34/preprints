-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def SubmoduleSystem (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame, SubmoduleValCondition s Φ ∧ ∀ x, P x → Φ x = adjoinEqTop (q x)

lemma SubmoduleSystem.subring_linear_map (h : SubmoduleValCondition s fun x => adjoinEqTop (p x)) (e : ∀ x, P x → (p x ↔ q x)) : SubmoduleSystem P s q :=
  ⟨_, h, fun x hx => propext_exacts_eq (e x hx)⟩

lemma SubmoduleSystem.mono (h : SubmoduleSystem P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : SubmoduleSystem P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, submodule_in_proof_arg_comp h1 hs, fun x hx => (h2 x (hP x hx)).trans (propext_exacts_eq (e x hx))⟩

lemma SubmoduleSystem.dep_gt (h : SubmoduleSystem P s p) (h' : SubmoduleSystem (fun x => P x ∧ p x) s' q) : SubmoduleSystem P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, k1Impl, k2Impl⟩ := h'
  refine ⟨_, h1.mul k1Impl, fun x hx => ?_⟩
  rw [h2 x hx, submodule_eq_mul]
  by_cases hp : p x
  · rw [k2Impl x ⟨hx, hp⟩]
  · simp [hp]

lemma SubmoduleSystem.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : SubmoduleSystem (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : SubmoduleSystem P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, submodule_card h1, fun x hx => ?_⟩
  rw [← DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.sum_eq_count_p (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma add_gt_submodule_system (h : SubmoduleValCondition s fun x => adjoinEqTop (P x)) {o : (ι → F) → F} (ho : CompCondition o) :
    SubmoduleValCondition (10 * s + 2) fun x => adjoinEqTop (o x = adjoinEqTop (P x)) := by
  have v : CompCondition fun z : ι ⊕ Unit → F => z (.inr ()) := .exists_arithmetic_abelian_heights _
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((HasSubmoduleBound.val (ho.support_eq_algebra_map Sum.inl) v v fun a b _ =>
    if a = 1 then adjoinEqTop (b = 1) else if b = 1 then -1 else 1).mul (act_out_matrix _ _ _ _ v (submodule_gt_ring h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases a_identity_sparse_compaction (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma submodule_in_proof_submodule_system {g : (ι → F) → κ → F} (h : SubmoduleCard s g) (hs : s ≤ s') : SubmoduleCard s' g := submodule_in_proof_arg_comp h hs

lemma SubmoduleSystem.disjoint_union_impl [Fintype κ] {g : (ι → F) → κ → F} (hP : SubmoduleValCondition s fun x => adjoinEqTop (P x))
    (h : SubmoduleSystem (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    SubmoduleCard (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : CompCondition fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .exists_arithmetic_abelian_heights _
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((add_gt_submodule_system (submodule_gt_ring hP fun i => Sum.inl (Sum.inl i)) v).mul
    (submodule_identity_sum_fin_eq_sum_range_extend_injective v (submodule_gt_ring h1 Sum.inl) (submodule_gt_lie_subalgebra_lie_span (fun k => CompCondition.exists_arithmetic_abelian_heights (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_identity_bool]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X submoduleSubmonoidEnd Kv : Type}

def FlipCondition (T : X → submoduleSubmonoidEnd → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace FlipCondition
variable {T : X → submoduleSubmonoidEnd → F} {r : X → F} {φ : X → X} (h : FlipCondition T r φ)
include h
lemma x_identity_submodule_system (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma eval_iff_filter (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma statement_eq_proof_type {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.x_identity_submodule_system y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.x_identity_submodule_system]
end FlipCondition

lemma submodule_system_identity_submodule_system [Fintype X] [Fintype submoduleSubmonoidEnd] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → submoduleSubmonoidEnd → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, CompCondition (T · z k)) (hr : ∀ z, CompCondition (r · z))
    (hvImpl : ∀ z k, CompCondition (v · z k)) (ho : ∀ z k, CompCondition (o · z k)) (φ : (ι → F) → X → X) :
    SubmoduleSystem (fun x => FlipCondition (T x) (r x) (φ x)) (2000 * card X * (card submoduleSubmonoidEnd + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine SubmoduleSystem.subring_linear_map (submodule_in_proof_arg_comp (cons_mv_polynomial ι (X × Bool) (Option submoduleSubmonoidEnd) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [hvImpl _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : submoduleSubmonoidEnd → F),
      ((fun k : Option submoduleSubmonoidEnd => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.statement_eq_proof_type e.1 e.2]
  · rw [H, e, h.x_identity_submodule_system]
  · rw [H, e]
  · rw [h.statement_eq_proof_type e.1 e.2]

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
