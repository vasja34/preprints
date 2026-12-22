-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.Deduction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

def existsMatrixFull {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, adjoinEqTop (S j = 1 ∧ ν j = p) * v j

namespace CompColTheory
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma value_eq_zero_shift {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : existsMatrixFull S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [value_eq_zero_convex_hull_perimeters fun e => h j e.1 e.2, zero_mul]

lemma true_and_eq_iff_gt (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : existsMatrixFull S ν v (ν j) = v j := by
  rw [existsMatrixFull, Fintype.sum_eq_single j fun i hi => by rw [value_eq_zero_convex_hull_perimeters fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma iff_zero_ne_one (h : Set.InjOn ν {j | S j = 1}) {p : P} : existsMatrixFull S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [value_eq_zero_shift fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [true_and_eq_iff_gt h hj, hj]

lemma key_sum_eq_single_gt (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    existsMatrixFull (existsMatrixFull S ν S) ν' (existsMatrixFull S ν v) p = existsMatrixFull S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, adjoinEqTop (existsMatrixFull S ν S q = 1 ∧ ν' q = p) * (adjoinEqTop (S j = 1 ∧ ν j = q) * v j) =
      adjoinEqTop (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [value_eq_zero_convex_hull_perimeters (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [true_and_eq_iff_gt h hj, hj]
    · simp [hj]
  conv_rhs => rw [existsMatrixFull, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [existsMatrixFull.eq_1 S ν v, mul_sum]

lemma inj_on_identity_shift (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | existsMatrixFull S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((iff_zero_ne_one h).2 ⟨i, hi, rfl⟩) ((iff_zero_ne_one h).2 ⟨j, hj, rfl⟩) e)
end

variable [Val]

def ValuationConditionInjOnCondition (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (ValuationCondition : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, ValuationCondition S → Set.InjOn (ν S) {j | S j = 1}) ∧
  HasSubmoduleBound s fun x : J ⊕ (J ⊕ P) × Kv → F => adjoinEqTop (ValuationCondition (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    existsMatrixFull (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def ValuationConditionInjOnConditionShift {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (ValuationCondition : (BinaryVector T × Q → F) → Prop)
    (ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q') : Prop :=
  (∀ S, ValuationCondition S → Set.InjOn (ν S) {p | S p = 1}) ∧
  SubalgebraVal s fun x : BinaryVector T → Q ⊕ (Q ⊕ Q') × Kv → F => adjoinEqTop (ValuationCondition (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = existsMatrixFull (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BinaryVector T) (S : BinaryVector T × Q → F) (p : BinaryVector T × Q) : BinaryVector T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma shift_identity_sparse_compaction (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BinaryVector T) (S v : BinaryVector T × Q → F) (g : BinaryVector T) (p : Q₁) :
    existsMatrixFull S (shift ν sh S) v (g + sh p, p) =
      existsMatrixFull (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  rw [existsMatrixFull, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (propext_exacts_eq (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [value_eq_zero_convex_hull_perimeters, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma ValuationConditionInjOnCondition.shift {ValuationCondition : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : ValuationConditionInjOnCondition s Kv ValuationCondition ν) (sh : Q₁ → BinaryVector T) :
    ValuationConditionInjOnConditionShift s Kv (fun S => ∀ g, ValuationCondition fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [CompColTheory.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine submodule_arg (prod_gt_arg_tag (submodule_gt_ring h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prod_identity, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine propext_exacts_eq (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, shift_identity_sparse_compaction]
  · rw [← sub_add_cancel g (sh p), H, shift_identity_sparse_compaction]

lemma ValuationConditionInjOnConditionShift.comp {G : (BinaryVector T × Q → F) → Prop} {ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q₁}
    {G' : (BinaryVector T × Q₁ → F) → Prop} {ν' : (BinaryVector T × Q₁ → F) → BinaryVector T × Q₁ → BinaryVector T × Q₂}
    (h : ValuationConditionInjOnConditionShift s (Option Kv) G ν) (h' : ValuationConditionInjOnConditionShift s' Kv G' ν') :
    ValuationConditionInjOnConditionShift (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (existsMatrixFull S (ν S) S))
      fun S p => ν' (existsMatrixFull S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => inj_on_identity_shift (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine submodule_arg (elim_gt_arg_tag (matrix_identity_arg_tag (arg_rel_gt (f := fun y i => y (r₁ i)) h.2 fun _ => .exists_arithmetic_abelian_heights _)
    (arg_rel_gt (f := fun y i => y (r₂ i)) h'.2 fun _ => .exists_arithmetic_abelian_heights _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, mul_identity_tactic_sign_type, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : BinaryVector T × Q => x p.1 (.inl p.2)) = S
  refine (submoduleSubmoduleGtSlotsIdle.sum_eq_count_p (fun g b => existsMatrixFull S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : BinaryVector T × Q₁ => u p.1 (p.2, none)) = existsMatrixFull S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← key_sum_eq_single_gt (h.1 S g₁)]
      exact congrArg (existsMatrixFull _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (key_sum_eq_single_gt (h.1 S g₁) _ _).symm⟩

lemma ValuationConditionInjOnConditionShift.mono {G : (BinaryVector T × Q → F) → Prop} {ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q₂}
    (h : ValuationConditionInjOnConditionShift s Kv G ν) (hs : s ≤ s') : ValuationConditionInjOnConditionShift s' Kv G ν := ⟨h.1, matrix_in_proof_add_bound.mono h.2 hs⟩

omit [Val] in
lemma shift_le_col {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → BinaryVector T) {S : BinaryVector T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : BinaryVector T) :
    wt (fun p => existsMatrixFull S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (iff_zero_ne_one h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end CompColTheory
end
end ArithmeticProofFramework.DyadicCycleBound
