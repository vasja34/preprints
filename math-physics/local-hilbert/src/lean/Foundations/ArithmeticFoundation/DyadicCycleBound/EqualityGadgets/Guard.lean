-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory

section equivFinEqualityGadgets
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def existsMvPolynomialAeval (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma add_eq_equiv_fin (w : I → ℕ) (i : I) :
    existsMvPolynomialAeval w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, existsMvPolynomialAeval, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma add_bound_guard (h : Fintype.equivFin I i < Fintype.equivFin I i') : existsMvPolynomialAeval w i + w i ≤ existsMvPolynomialAeval w i' := by
  rw [add_eq_equiv_fin, existsMvPolynomialAeval]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma add_le_sum_guard (w : I → ℕ) (i : I) : existsMvPolynomialAeval w i + w i ≤ ∑ i, w i := by
  rw [add_eq_equiv_fin]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma i_identity_guard (hk : k < w i) (hk' : k' < w i') (h : existsMvPolynomialAeval w i + k = existsMvPolynomialAeval w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := add_bound_guard (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := add_bound_guard (w := w) e; omega

lemma add_eq_s (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ existsMvPolynomialAeval w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨existsMvPolynomialAeval w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (add_le_sum_guard w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : existsMvPolynomialAeval w i + k = existsMvPolynomialAeval w i' + k' := congrArg Fin.val h
    obtain rfl := i_identity_guard k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end equivFinEqualityGadgets

variable {𝓦 : ZeroRelativeInequalityAtSubmodule} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def cardBound (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma card_bound_identity {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : cardBound en sl θ v (p, sl a) = θ a p := by
  simp only [cardBound, ite_eq_left h, hi.extend_apply]

lemma submodule_completion_identity {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) : ∑ θ : S → P → 𝓦.W, Φ (cardBound en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, adjoinEqTop (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        adjoinEqTop (SubmoduleCompletion en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (cardBound (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← card_bound_identity (en := en) hi θ ⟨true, rfl⟩, h, card_bound_identity hi θ' ⟨true, rfl⟩]
  · by_contra hNeInProof
    have b1_impl := prod_identity_indep (right_ne_zero_of_mul hNeInProof)
    have b2_impl := prod_identity_indep (left_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [card_bound_identity hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(b1_impl p _ hQ.2).symm, rfl]
    · rw [b2_impl v (p, s) hQ, cardBound]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [one_identity_equivalence_loc, one_identity_equivalence_loc, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [card_bound_identity hi _ ⟨false, rfl⟩, card_bound_identity hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [cardBound]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def evalEqUniv (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma row_identity_guard {n : ℕ} (h : n < z) : (evalEqUniv z n : ℕ) = n := Nat.mod_eq_of_lt h

def submoduleGuard (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : SubmoduleAddMonoidAlgebraFrame :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, evalEqUniv z (o + q.2))) else 1

lemma relative_inequality_at_submodule (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} (hA : ∀ v, 𝓦.RelativeInequalityAt _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.RelativeInequalityAt (Λ ⊕ P × Fin z) (submoduleGuard eg A on o v) := by
  unfold submoduleGuard
  by_cases h : on
  · simpa only [h, ite_true] using ZeroRelativeInequalityAtSubmodule.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.coeff_eq_support 1 (.inr rfl)

lemma submodule_gt_guard (eg : V → E → P) (equivFinGuard : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) (hA : ∀ i v, 𝓦.RelativeInequalityAt _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (cardGuard : M ≤ z) :
    RelativeInequalityAtElimCondition (card V * (card P * M + subgroupEquivEval on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => submoduleGuard eg (A i) (on i) (existsMvPolynomialAeval wd i) v := by
  refine ⟨fun v i => relative_inequality_at_submodule eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (cand_le fun i hi => ?_), fun x => ?_⟩
  · rw [sum_identity_relative_inequality_at]
    refine sum_le_card_nsmul _ _ _ fun p _ => (cand_le fun s h => h.2).trans ?_
    simp [dep_identity_cond_nonempty_of_card_le, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => evalEqUniv z (existsMvPolynomialAeval wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have hAddIdentityGuard : ∀ a : Σ i : {i // on i}, Fin (m i), existsMvPolynomialAeval wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ add_le_sum_guard wd a.1)
  have val : ∀ a, (sl a : ℕ) = existsMvPolynomialAeval wd a.1 + a.2 := fun a => row_identity_guard ((hAddIdentityGuard a).trans_le cardGuard)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (i_identity_guard (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ hAddIdentityGuard a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := add_eq_s (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prod_identity, id]
  rw [← submodule_completion_identity hi hr fun y => ∏ v, ∏ i, submoduleGuard eg (A i) (on i) (existsMvPolynomialAeval wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → SubmoduleAddMonoidAlgebraFrame, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, submoduleGuard, ← prod_eq_sum_tactic_sign_type]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (card_bound_identity hi θ (equivFinGuard v e) ⟨i, k⟩).symm

lemma RelativeInequalityAtElimCondition.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame} (h : RelativeInequalityAtElimCondition N en n g cl lv op) (supportLeLog : I → Prop) :
    RelativeInequalityAtElimCondition (N + card V * subgroupEquivEval supportLeLog) en n (fun x => adjoinEqTop (∀ i, ¬ supportLeLog i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => adjoinEqTop (¬ supportLeLog i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.coeff_eq_support _ (by by_cases h : supportLeLog i; exacts [.inl (value_eq_zero_convex_hull_perimeters (not_not.2 h)), .inr (one_identity_equivalence_loc h)])
  · simp only [inl_identity_relative_inequality_at, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => cand_le fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => one_identity_equivalence_loc h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prod_identity,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
