-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ValuationConditionGt
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

namespace LengthOfFnLengthNilTheory
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def HitImpl (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def equivPermSparseCompaction (a : J) : F := A a + adjoinEqTop (HitImpl E g A B a)
def equivPermAdjoinEqTop (s : J) : F := B s + adjoinEqTop (HitImpl E g A B (g.symm s))
def equivPermNofunBefore : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: valuationLtIsAlgebraic, A, B, a => if HitImpl E g A B a then some (g a) else equivPermNofunBefore valuationLtIsAlgebraic (equivPermSparseCompaction E g A B) (equivPermAdjoinEqTop E g A B) a

variable {E g A B} {valuationLtIsAlgebraic : List (Equiv.Perm J)} {a a' s : J}

lemma equiv_perm_iff : equivPermSparseCompaction E g A B a = 1 ↔ A a = 1 ∧ ¬ HitImpl E g A B a := by
  by_cases h : HitImpl E g A B a
  · simp [equivPermSparseCompaction, h, h.1]
  · simp [equivPermSparseCompaction, h]

lemma equiv_perm_iff_nofun_before : equivPermAdjoinEqTop E g A B s = 1 ↔ B s = 1 ∧ ¬ HitImpl E g A B (g.symm s) := by
  by_cases h : HitImpl E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [equivPermAdjoinEqTop, h, this]
  · simp [equivPermAdjoinEqTop, h]

lemma equiv_perm_identity_sparse_compaction (h : HitImpl E g A B a) : equivPermNofunBefore E (g :: valuationLtIsAlgebraic) A B a = some (g a) := by simp [equivPermNofunBefore, h]
lemma equiv_perm_identity_nofun_before (h : ¬ HitImpl E g A B a) : equivPermNofunBefore E (g :: valuationLtIsAlgebraic) A B a = equivPermNofunBefore E valuationLtIsAlgebraic (equivPermSparseCompaction E g A B) (equivPermAdjoinEqTop E g A B) a := by
  simp [equivPermNofunBefore, h]

lemma nil_absurd_eq (h : equivPermNofunBefore E valuationLtIsAlgebraic A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => exact absurd h nofun
  | cons g valuationLtIsAlgebraic ih =>
    by_cases c : HitImpl E g A B a
    · obtain rfl := Option.some.inj ((equiv_perm_identity_sparse_compaction c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((equiv_perm_identity_nofun_before c).symm.trans h)
      exact ⟨(equiv_perm_iff.1 h1).1, (equiv_perm_iff_nofun_before.1 h2).1, h3⟩

lemma equiv_perm_eq_none (h : HitImpl E g A B a) : equivPermNofunBefore E valuationLtIsAlgebraic (equivPermSparseCompaction E g A B) (equivPermAdjoinEqTop E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (equiv_perm_iff.1 (nil_absurd_eq e).1).2 h

lemma a_identity_nofun_before (h : equivPermNofunBefore E valuationLtIsAlgebraic A B a = some s) (h' : equivPermNofunBefore E valuationLtIsAlgebraic A B a' = some s) : a = a' := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => exact absurd h nofun
  | cons g valuationLtIsAlgebraic ih =>
    have detEqUniv : ∀ {a a'}, HitImpl E g A B a → ¬ HitImpl E g A B a' → equivPermNofunBefore E (g :: valuationLtIsAlgebraic) A B a = some s →
        equivPermNofunBefore E (g :: valuationLtIsAlgebraic) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((equiv_perm_identity_sparse_compaction c).symm.trans h)
      exact (equiv_perm_iff_nofun_before.1 (nil_absurd_eq ((equiv_perm_identity_nofun_before c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : HitImpl E g A B a <;> by_cases c' : HitImpl E g A B a'
    · rw [equiv_perm_identity_sparse_compaction c] at h
      rw [equiv_perm_identity_sparse_compaction c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (detEqUniv c c' h)
    · exact absurd h (detEqUniv c' c h')
    · exact ih ((equiv_perm_identity_nofun_before c).symm.trans h) ((equiv_perm_identity_nofun_before c').symm.trans h')

lemma s_distinct_nofun_before (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : equivPermNofunBefore E valuationLtIsAlgebraic A B a = none)
    (h' : ∀ a', equivPermNofunBefore E valuationLtIsAlgebraic A B a' ≠ some s) : ∀ g ∈ valuationLtIsAlgebraic, g a ≠ s := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => exact nofun
  | cons g valuationLtIsAlgebraic ih =>
    have c : ¬ HitImpl E g A B a := fun c => absurd ((equiv_perm_identity_sparse_compaction c).symm.trans h) nofun
    have c' : ¬ HitImpl E g A B (g.symm s) := fun c => h' _ ((equiv_perm_identity_sparse_compaction c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (equiv_perm_iff.2 ⟨ha, c⟩)
      (equiv_perm_iff_nofun_before.2 ⟨hs, c'⟩) ((equiv_perm_identity_nofun_before c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (equiv_perm_identity_nofun_before (equiv_perm_iff.1 (nil_absurd_eq n).1).2).trans n

lemma equiv_perm_identity_adjoin_eq_top : (adjoinEqTop (equivPermNofunBefore E (g :: valuationLtIsAlgebraic) A B a ≠ none) : F) =
    adjoinEqTop (HitImpl E g A B a) + adjoinEqTop (equivPermNofunBefore E valuationLtIsAlgebraic (equivPermSparseCompaction E g A B) (equivPermAdjoinEqTop E g A B) a ≠ none) := by
  by_cases c : HitImpl E g A B a
  · simp [equiv_perm_identity_sparse_compaction c, equiv_perm_eq_none c, c]
  · simp [equiv_perm_identity_nofun_before c, c]

lemma equiv_perm_identity_exists_matrix_full [Fintype J] (u : J → F) : existsMatrixFull (fun _ => 1) (equivPermNofunBefore E (g :: valuationLtIsAlgebraic) A B) u (some s) =
    adjoinEqTop (HitImpl E g A B (g.symm s)) * u (g.symm s) +
      existsMatrixFull (fun _ => 1) (equivPermNofunBefore E valuationLtIsAlgebraic (equivPermSparseCompaction E g A B) (equivPermAdjoinEqTop E g A B)) u (some s) := by
  rw [← sum_identity_bool (g.symm s) fun a => adjoinEqTop (HitImpl E g A B a) * u a, existsMatrixFull, existsMatrixFull, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : HitImpl E g A B a
  · simp [equiv_perm_identity_sparse_compaction c, equiv_perm_eq_none c, c, Equiv.eq_symm_apply]
  · simp [equiv_perm_identity_nofun_before c, c]
end

lemma submodule_gt_elim_nofun_before {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → SubmoduleAddMonoidAlgebraFrame}
    (h : ∀ k, HasSubmoduleBound s fun x : ι ⊕ κ → F => adjoinEqTop (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : HasSubmoduleBound s' Φ) :
    HasSubmoduleBound (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  SubmoduleCard.use (submodule_in_proof_const (submodule_gt h) fun _ => propext_exacts_eq funext_iff) h'

lemma submodule_gt_nofun_before {subalgebraInrGt : Type} (L : Finset subalgebraInrGt) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → subalgebraInrGt → F},
    CompCondition o → CompCondition a → CompCondition b → (∀ t, CompCondition (f · t)) → (∀ t, CompCondition (f' · t)) →
    HasSubmoduleBound (129 * #L + 1) fun x => adjoinEqTop (o x = adjoinEqTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => submodule_in_proof_const (submodule_gt_arg_comp ho ha hb fun o a b => o = adjoinEqTop (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.exists_arithmetic_abelian_heights (.inr ())) (ha.support_eq_algebra_map .inl) (hb.support_eq_algebra_map .inl) (fun t => (hf t).support_eq_algebra_map .inl)
      fun t => (hf' t).support_eq_algebra_map .inl
    have step := submodule_gt_sum_fin_eq_sum_range_extend_injective (ι := ι ⊕ Unit) (ho.support_eq_algebra_map .inl) (.exists_arithmetic_abelian_heights (.inr ())) ((hf t).support_eq_algebra_map .inl) ((hf' t).support_eq_algebra_map .inl)
      fun o w c c' => o = w * adjoinEqTop (c = c')
    refine (submodule_gt_elim_nofun_before (G := fun x _ => adjoinEqTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, mul_identity_tactic_sign_type, forall_mem_insert]
    exact congrArg (fun p => adjoinEqTop (o x = adjoinEqTop p)) (propext (by tauto))

variable {J subalgebraInrGt Kv : Type} [Fintype J] [Fintype subalgebraInrGt] [Fintype Kv]

lemma submodule_gt_equiv_perm (valuationLtIsAlgebraic : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → subalgebraInrGt → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, CompCondition (A · a)) → (∀ s, CompCondition (B · s)) → (∀ a, CompCondition (m · a)) →
    (∀ a t, CompCondition (f · a t)) → (∀ s t, CompCondition (f' · s t)) → (∀ a v, CompCondition (u · a v)) → (∀ s v, CompCondition (o · s v)) →
    HasSubmoduleBound ((400 * valuationLtIsAlgebraic.length + 1) * (card J * (card subalgebraInrGt + card Kv + 1))) fun x =>
      adjoinEqTop ((∀ a, m x a = adjoinEqTop (equivPermNofunBefore (fun a s => ∀ t, f x a t = f' x s t) valuationLtIsAlgebraic (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = existsMatrixFull (fun _ => 1) (equivPermNofunBefore (fun a s => ∀ t, f x a t = f' x s t) valuationLtIsAlgebraic (A x) (B x))
          (u x · v) (some s)) := by
  induction valuationLtIsAlgebraic with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (submodule_gt_host (submodule_gt fun a => submodule_gt_arg_comp (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (submodule_gt fun p : J × Kv => submodule_gt_arg_comp (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card subalgebraInrGt)]
    · simp [equivPermNofunBefore, existsMatrixFull]
  | cons g valuationLtIsAlgebraic ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have toLexIdentity : ∀ {φ : (ι → F) → F}, CompCondition φ →
        CompCondition fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.support_eq_algebra_map fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, CompCondition fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .exists_arithmetic_abelian_heights _
    have hSupportMembership := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _)
      (fun a t => toLexIdentity (hf a t)) (fun s t => toLexIdentity (hf' s t)) (fun a v => toLexIdentity (hu a v)) fun _ _ => .exists_arithmetic_abelian_heights _
    have update := submodule_gt_elim_nofun_before (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact submodule_in_proof_arg_comp (submodule_gt_arg_comp (.exists_arithmetic_abelian_heights _) (toLexIdentity (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact submodule_in_proof_arg_comp (submodule_gt_arg_comp (.exists_arithmetic_abelian_heights _) (toLexIdentity (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact submodule_in_proof_arg_comp (submodule_gt_arg_comp (.exists_arithmetic_abelian_heights _) (toLexIdentity (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact submodule_gt_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights _) (toLexIdentity (ho s v)) (hh (g.symm s)) (toLexIdentity (hu (g.symm s) v)) fun w c h y => w = c + h * y) hSupportMembership
    have round := submodule_gt_elim_nofun_before (G := fun x a => adjoinEqTop (HitImpl (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => submodule_in_proof_const (submodule_gt_nofun_before univ (.exists_arithmetic_abelian_heights (.inr a)) ((hA a).support_eq_algebra_map .inl) ((hB (g a)).support_eq_algebra_map .inl)
        (fun t => (hf a t).support_eq_algebra_map .inl) fun t => (hf' (g a) t).support_eq_algebra_map .inl) fun x => by simp [HitImpl]) update
    refine round.mono ?_ fun x => propext_exacts_eq ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card subalgebraInrGt), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, equiv_perm_identity_adjoin_eq_top, equiv_perm_identity_exists_matrix_full, flip]
    rfl

end LengthOfFnLengthNilTheory

open LengthOfFnLengthNilTheory in
theorem mul_le_card_nofun_before : ∃ c, ∀ (J subalgebraInrGt Kv : Type) [Fintype J] [Fintype subalgebraInrGt] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option subalgebraInrGt → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : subalgebraInrGt → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      HasSubmoduleBound (c * q ^ 2 * card J * (card subalgebraInrGt + card Kv + 1)) fun x : Bool × J × Option subalgebraInrGt ⊕ J ⊕ Bool × J × Kv → F =>
        adjoinEqTop ((∀ a, x (.inr (.inl a)) = adjoinEqTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = existsMatrixFull (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J subalgebraInrGt Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := card_lt_mul (J := J) q
  refine ⟨fun k => equivPermNofunBefore (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => a_identity_nofun_before, fun k a s => nil_absurd_eq,
    fun k γ => ?_, ?_⟩
  · by_contra factorialBound
    rw [not_or, not_le, not_le] at factorialBound
    obtain ⟨r, a, ha, hs⟩ := hg _ _ factorialBound.1 factorialBound.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, s3Impl⟩ := mem_filter.1 hs
    refine s_distinct_nofun_before ?_ ?_ ?_ a3 s3Impl (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine submodule_in_proof_arg_comp (submodule_gt_equiv_perm (List.ofFn g) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ _ => .exists_arithmetic_abelian_heights _)
      (fun _ _ => .exists_arithmetic_abelian_heights _) (fun _ _ => .exists_arithmetic_abelian_heights _) fun _ _ => .exists_arithmetic_abelian_heights _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end ArithmeticProofFramework.DyadicCycleBound
