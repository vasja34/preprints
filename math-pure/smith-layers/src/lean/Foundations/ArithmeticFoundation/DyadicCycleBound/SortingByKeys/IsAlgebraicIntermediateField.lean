-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.CondExacts
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.Extend

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {submoduleSubmonoidEnd Kv : Type} {η : ℕ}

abbrev ValuationSubringValuationCondition (η : ℕ) := BinaryVector η × BinaryVector η
abbrev SubmoduleMatchingTransfer (η : ℕ) := BinaryVector η × F × BinaryVector η
lemma card_eq_pow_card : card (ValuationSubringValuationCondition η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma card_eq_pow_is_algebraic_intermediate_field : card (SubmoduleMatchingTransfer η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def evalEqUniv (c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (m : ValuationSubringValuationCondition η → BinaryVector η) (i : ValuationSubringValuationCondition η) : SubmoduleMatchingTransfer η := (i.1, inlSubDep c i, m i)
def valuationBoundCharTwoMid (c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (m : ValuationSubringValuationCondition η → BinaryVector η) : SubmoduleMatchingTransfer η → Option (Bool × Fin η) → F :=
  valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c m) fun i => elimCondExacts (condExacts i.2 (lead c Prod.fst i))

lemma row_injective {c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F} {m : ValuationSubringValuationCondition η → BinaryVector η} (h : NameSpanChartKindData c Prod.fst m) (i j : ValuationSubringValuationCondition η) (a : ClosedAppSubAppData c i)
    (b : ClosedAppSubAppData c j) (e : evalEqUniv c m i = evalEqUniv c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

lemma elim_identity_is_algebraic_intermediate_field {V : Type} [Zero V] {c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F} {m : ValuationSubringValuationCondition η → BinaryVector η} (h : RangeRenaming c)
    (hm : ∀ i, ClosedAppSubAppData c i → m (subDep c i) = m i) (hn : NameSpanChartKindData c Prod.fst m) (v : ValuationSubringValuationCondition η → V) (u : SubmoduleMatchingTransfer η → V) :
    ((∀ s, valuationBoundCharTwoMid c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : BinaryVector η, InlIdentityInlCondition (fun n : BinaryVector η ⊕ F × BinaryVector η =>
          Sum.elim (fun _ => 0) (fun n => valuationBoundCharTwoMid c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => valuationBoundCharTwoMid c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : BinaryVector η, InlIdentityInlCondition (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => valuationBoundCharTwoMid c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => valuationBoundCharTwoMid c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c m) v ∧ ∀ i, ClosedAppSubAppData c i → v i = v (subDep c i) := by
  have fl : ∀ s, valuationBoundCharTwoMid c m s none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ evalEqUniv c m i = s := iff_unfold (r := none) fun _ => rfl
  have polynomialInProof : ∀ i, ClosedAppSubAppData c i → valuationBoundCharTwoMid c m (evalEqUniv c m i) = elimCondExacts (condExacts i.2 (lead c Prod.fst i)) := fun i a =>
    dite_eq_left_dite_eq_right_eq (row_injective hn) a
  rw [sub_dep_identity h m Prod.fst Prod.fst, card_factorial_identity (ac := ClosedAppSubAppData c) Prod.fst Prod.snd fun i => (inlSubDep c i, m i),
    value_eq_zero_valuation_strict_bound (row_injective hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (sub_dep_tag_zero h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (sub_dep_tag_zero h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [evalEqUniv, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (polynomialInProof i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [evalEqUniv, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (polynomialInProof i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

lemma submodule_gt_valuation_bound_is_algebraic_intermediate_field (hc : CardColCondition) (submoduleSubmonoidEnd : Type) [Fintype submoduleSubmonoidEnd] (η : ℕ) : ∃ col : (ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) → ValuationSubringValuationCondition η → BinaryVector η,
    (∀ c, RangeRenaming c → (∀ i, ClosedAppSubAppData c i → col c (subDep c i) = col c i) ∧ NameSpanChartKindData c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (o : (ι → F) → SubmoduleMatchingTransfer η → Option (Bool × Fin η) → F),
      (∀ j t, CompCondition (c · j t)) → (∀ s t, CompCondition (o · s t)) →
      HasSubmoduleBound (3 * 10 ^ 14 * 2 ^ (2 * η) * (card submoduleSubmonoidEnd + η + 1) ^ 5) fun x => adjoinEqTop (o x = valuationBoundCharTwoMid (c x) (col (c x)) ∧ RangeRenaming (c x)) := by
  have hJImpl : card (ValuationSubringValuationCondition η) = 2 ^ (2 * η) := card_eq_pow_card
  obtain ⟨col, h1, h2⟩ := exists_col_submodule hc (ValuationSubringValuationCondition η) submoduleSubmonoidEnd (Fin η) (σ := 2 * η) (η := η) hJImpl.le (by omega)
  have h3 := fun c (h : RangeRenaming c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, CompCondition fun x : ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .exists_arithmetic_abelian_heights _
  have hInlIdentityIsAlgebraicIntermediateField : ∀ j t, CompCondition fun x : ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).support_eq_algebra_map Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_host (h1 _ _ (fun _ => Prod.fst) _ hInlIdentityIsAlgebraicIntermediateField (fun _ _ => .const _) (lb false))
    (submodule_gt_lab (M := 3 * 2 ^ (2 * η)) (b := 9 * (card submoduleSubmonoidEnd + η + 1)) (lab := fun _ => Prod.fst) hInlIdentityIsAlgebraicIntermediateField (fun _ _ => .const _)
      (lb true) (card_eq_pow_card.le.trans (by omega)) hM (by simp; omega)))
    (submodule_gt_act_cond_exacts (M := 3 * 2 ^ (2 * η)) (b := 9 * (card submoduleSubmonoidEnd + η + 1))
      (ν := fun x => evalEqUniv (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => condExacts i.2 fun t => x (.inr (true, i, t))) elimInjective (fun j => hInlIdentityIsAlgebraicIntermediateField j (.inl true))
      (fun j => elim_injective_gt (fun _ => .const _) (hInlIdentityIsAlgebraicIntermediateField j _) (lb false j)) (fun j => cond_exacts_gt (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).support_eq_algebra_map Sum.inl) ((congrArg₂ (· + ·) card_eq_pow_card card_eq_pow_is_algebraic_intermediate_field).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, repr_identity_cond_exacts]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, e3Impl⟩
      rw [e1, act_iff_out injective_elim_injective (row_injective (h3 _ h))] at e3Impl
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [valuationBoundCharTwoMid, ← e2] using e3Impl
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (act_iff_out injective_elim_injective (row_injective (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (ValuationSubringValuationCondition η), hJImpl, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card submoduleSubmonoidEnd + η + 2 * η + 1) ^ 5 ≤ (3 * (card submoduleSubmonoidEnd + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card submoduleSubmonoidEnd + η + 1) ^ 3 ≤ (card submoduleSubmonoidEnd + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card submoduleSubmonoidEnd + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card submoduleSubmonoidEnd + η + 1) ^ 5 = y, (card submoduleSubmonoidEnd + η + 1) ^ 3 = z, (card submoduleSubmonoidEnd + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

abbrev RoleInProof (η : ℕ) (Kv : Type) := SubmoduleMatchingTransfer η × (Option (Bool × Fin η) ⊕ Kv)

def isAlgebraicIntermediateFieldSparseCompaction (x : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ RoleInProof η Kv → F) (p : Bool × BinaryVector η) :
    (BinaryVector η ⊕ F × BinaryVector η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (elimCond (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (elimCond (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma inr_inl_gt_is_algebraic_intermediate_field (p n) : CompCondition fun x : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ RoleInProof η Kv → F => isAlgebraicIntermediateFieldSparseCompaction x p n := by
  have : Nonempty (ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ RoleInProof η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine elim_cond_gt ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .exists_arithmetic_abelian_heights _ | exact .const _

lemma submodule_eq_elim (hc : CardColCondition) (submoduleSubmonoidEnd Kv : Type) [Fintype submoduleSubmonoidEnd] [Fintype Kv] (η : ℕ) :
    ∃ L : (ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ RoleInProof η Kv → F) → SubmoduleAddMonoidAlgebraFrame,
      HasSubmoduleBound (3 * 10 ^ 14 * 2 ^ (2 * η) * (card submoduleSubmonoidEnd + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧
      ∀ x, prImpl x = ∑ a, L (Sum.elim x a) * ∏ p, prImpl (isAlgebraicIntermediateFieldSparseCompaction (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := submodule_gt_valuation_bound_is_algebraic_intermediate_field hc submoduleSubmonoidEnd η
  refine ⟨_, submodule_in_proof_arg_comp (submodule_gt_host (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .exists_arithmetic_abelian_heights _) fun _ _ => .exists_arithmetic_abelian_heights _) (submodule_gt fun s : SubmoduleMatchingTransfer η => submodule_gt fun k : Kv => submodule_gt_arg_comp
      (.exists_arithmetic_abelian_heights (.inr (s, .inl none))) (.exists_arithmetic_abelian_heights (.inr (s, .inr k))) (.exists_arithmetic_abelian_heights (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [card_eq_pow_is_algebraic_intermediate_field, mul_one]), fun x => SignTypeExactsCondition.adjoin_eq_top _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, isAlgebraicIntermediateFieldSparseCompaction, Bool.cond_true, Bool.cond_false, elim_cond_identity, prod_identity,
    mul_identity_tactic_sign_type, range_renaming_identity_tag_zero x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : ValuationSubringValuationCondition η → Kv → F := fun i k => x (i, .inr k)
  refine (submoduleSubmoduleGtSlotsIdle.sum_eq_count_p (fun p => p.2.elim (valuationBoundCharTwoMid c (col c) p.1) (valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : RangeRenaming c => elim_identity_is_algebraic_intermediate_field h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem card_submodule_is_algebraic_intermediate_field (hc : CardColCondition) (T η : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
    (hJImpl : card J ≤ 2 ^ (2 * η)) :
    SubmoduleCardConditionBoxEmpty (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card submoduleSubmonoidEnd + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card submoduleSubmonoidEnd + η + 1)) (submoduleSparseCompaction (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleSparseCompaction (Q := Q × Bool × BinaryVector η) (J := Fin 3 × BinaryVector η) (submoduleSubmonoidEnd := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, StarCastGtCondition.det_log one_gt,
      fun x => SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.ack_membership, fun p => isEmptyElim p.1.1, fun x => by simp [submoduleSparseCompaction]⟩
  obtain ⟨L, l1, l2_impl, exp_le_norm⟩ := submodule_eq_elim hc submoduleSubmonoidEnd Kv η
  have H := ((embedding_nonempty_of_card_le_extend (T := T) (Q := Q) (Kv := Kv) (hJImpl.trans card_eq_pow_card.ge) (le_refl (card submoduleSubmonoidEnd))).trans
    (prod_gt_extend isAlgebraicIntermediateFieldSparseCompaction l1 l2_impl inr_inl_gt_is_algebraic_intermediate_field exp_le_norm)).trans
    (embedding_nonempty_of_card_le_extend (Q := Q × Bool × BinaryVector η) (J' := Fin 3 × BinaryVector η) (powLtPowIffRight := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card submoduleSubmonoidEnd + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card submoduleSubmonoidEnd + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, card_eq_pow_is_algebraic_intermediate_field]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card submoduleSubmonoidEnd = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
